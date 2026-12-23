import Canon.DerivedGeometry.Atlas
import Canon.Lemmas.DerivedGeometry.AffineMorphism.Atlas
import Canon.Lemmas.DerivedGeometry.Postnikov.DiscreteClasses
import Canon.Lemmas.DerivedGeometry.SchemeStackCover.PointLocus
import Canon.Lemmas.DerivedGeometry.SingularSupport.AnnihilatesImageSmooth
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.AtlasFields
import Canon.Lemmas.InfinityCat.LocalizationRestriction

/-!
# The part of a prestack covered by a family of points

The points of a prestack every prime of which is reached from a family of points form the part
covered by the family.  It is seen on points with values in fields: a point is in it exactly when
every point under it over a field comes after extending the field under a member.  So it contains
the targets of edges out of it and is local for joint surjectivity on spectra, and parts with these
two properties of a derived stack are derived stacks.

With the bundle of an affine chart as the family, this is the open substack of bundles met by the
chart.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I, Chapter 2.

## Main definitions and results

* `LanglandsSpectral.coveredLocus π q u`: the points covered by `u`.
* `LanglandsSpectral.mem_coveredLocus_iff_fields`: the criterion on fields.
* `LanglandsSpectral.IsCoverDetected q P`: membership is local for joint surjectivity on spectra.
* `LanglandsSpectral.isDerivedStack_of_isCoverDetected`: such parts of derived stacks are derived
  stacks.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

noncomputable section

namespace LanglandsSpectral

open DerivedGeometry

variable {k : Type u} [CommRing k]

section Definition

variable {B Y : SSet.{u + 1}} (π : B ⟶ nerve (CommAlgCat.{u} k)) (q : Y ⟶ B) {ι : Type (u + 1)}
  (u : ι → Y _⦋0⦌)

/-- The points every prime of which is seen along an edge to a point under a member of the
family. -/
def coveredLocus : Set (Y _⦋0⦌) :=
  {y | ∀ P : PrimeSpectrum (pointRing π q y), ∃ (i : ι) (z : Y _⦋0⦌) (e : Edge y z)
    (_ : Edge (u i) z), P ∈ Set.range (PrimeSpectrum.comap (pointMap π q e).hom.toRingHom)}

/-- Membership is local for joint surjectivity on spectra: a point is in `P` when all its primes
are seen along edges into `P`. -/
def IsCoverDetected (P : Set (Y _⦋0⦌)) : Prop :=
  ∀ x, (∀ p : PrimeSpectrum (pointRing π q x), ∃ (y : Y _⦋0⦌) (e : Edge x y), y ∈ P ∧
    p ∈ Set.range (PrimeSpectrum.comap (pointMap π q e).hom.toRingHom)) → x ∈ P

variable {π q u}

/-- The covered locus is local for joint surjectivity on spectra. -/
theorem isCoverDetected_coveredLocus [Quasicategory Y] :
    IsCoverDetected π q (coveredLocus π q u) := by
  intro x h p
  obtain ⟨y, e, hy, p', hp'⟩ := h p
  obtain ⟨i, z, f, d, hf⟩ := hy p'
  obtain ⟨g, ⟨t⟩⟩ := InfinityCat.exists_compStruct e f
  exact ⟨i, z, g, d, mem_range_pointMap_comp π q t hp' hf⟩

variable {Y' : SSet.{u + 1}}

/-- Inverse images along maps over the base are local for joint surjectivity on spectra. -/
theorem IsCoverDetected.preimage {P : Set (Y _⦋0⦌)} (hP : IsCoverDetected π q P) (r : Y' ⟶ Y) :
    IsCoverDetected π (r ≫ q) (r.app _ ⁻¹' P) := fun x h ↦
  hP _ fun p ↦ by
    obtain ⟨y, e, hy, he⟩ := h p
    exact ⟨r.app _ y, e.map r, hy, he⟩

/-- A point with an edge into `P` that is surjective on spectra is in `P`. -/
theorem IsCoverDetected.mem_of_surjective {P : Set (Y _⦋0⦌)} (hP : IsCoverDetected π q P)
    {x y : Y _⦋0⦌} (e : Edge x y)
    (he : Function.Surjective (PrimeSpectrum.comap (pointMap π q e).hom.toRingHom))
    (hy : y ∈ P) : x ∈ P :=
  hP x fun p ↦ ⟨y, e, hy, he p⟩

end Definition

section Fields

/-- The kernel of a map to a field, as a prime. -/
private def kernelPrime {A K : CommAlgCat.{u} k} (hK : IsField K) (f : A ⟶ K) : PrimeSpectrum A :=
  ⟨RingHom.ker f.hom.toRingHom,
    let := hK.toField
    RingHom.ker_isPrime _⟩

private theorem kernelPrime_comp {A B K : CommAlgCat.{u} k} (hK : IsField K) (f : A ⟶ B)
    (g : B ⟶ K) : kernelPrime hK (f ≫ g) =
      PrimeSpectrum.comap f.hom.toRingHom (kernelPrime hK g) :=
  rfl

/-- Maps to fields with one kernel become equal in a common extension. -/
private theorem exists_common_field {A K K' : CommAlgCat.{u} k} (hK : IsField K)
    (hK' : IsField K') (f : A ⟶ K) (f' : A ⟶ K') (h : kernelPrime hK f = kernelPrime hK' f') :
    ∃ (L : CommAlgCat.{u} k) (φ : K ⟶ L) (φ' : K' ⟶ L), IsField L ∧ f ≫ φ = f' ≫ φ' := by
  let := hK.toField
  let := hK'.toField
  obtain ⟨L, _, i, i', hii'⟩ := RingHom.exists_field_comp_eq_comp f.hom.toRingHom
    f'.hom.toRingHom (congrArg PrimeSpectrum.asIdeal h)
  let := (i.comp (algebraMap k K)).toAlgebra
  have hi' : ∀ c : k, i' (algebraMap k K' c) = algebraMap k L c := fun c ↦ by
    rw [← f'.hom.commutes c]
    refine (RingHom.congr_fun hii' (algebraMap k A c)).symm.trans ?_
    exact congrArg i (f.hom.commutes c)
  exact ⟨CommAlgCat.of k L, CommAlgCat.ofHom { i with commutes' := fun _ ↦ rfl },
    CommAlgCat.ofHom { i' with commutes' := hi' }, Field.toIsField L,
    CommAlgCat.hom_ext (AlgHom.ext fun x ↦ RingHom.congr_fun hii' x)⟩

variable {P : SSet.{u + 1}} {p : P ⟶ animatedAlgebras k}

/-- The maps of ordinary algebras along composable edges compose. -/
private theorem pointMap_comp {x y z : P _⦋0⦌} {a : Edge x y} {b : Edge y z} {c : Edge x z}
    (t : Edge.CompStruct a b c) :
    pointMap (animatedAlgebras.piZero k) p a ≫ pointMap (animatedAlgebras.piZero k) p b =
      pointMap (animatedAlgebras.piZero k) p c :=
  nerve.homEquiv_comp (t.map (p ≫ animatedAlgebras.piZero k))

/-- A point over a discrete algebra maps to another as soon as a map of their algebras carries
the map on `π₀` of an edge into the one to that of an edge into the other. -/
theorem nonempty_edge_discretePoint (hp : leftFibrations p) {y : P _⦋0⦌} {z z' : DiscretePoint p}
    (a : Edge y z.pt) (a' : Edge y z'.pt) (φ : z.R ⟶ z'.R)
    (h : pointMap (animatedAlgebras.piZero k) p a ≫ z.ringIso.hom ≫ φ =
      pointMap (animatedAlgebras.piZero k) p a' ≫ z'.ringIso.hom) :
    Nonempty (Edge z.pt z'.pt) := by
  have := animatedAlgebras.quasicategory k
  let ā : Edge (p.app _ y) (discreteVertex z.R) := (a.map p).ofEq rfl z.over
  let ā' : Edge (p.app _ y) (discreteVertex z'.R) := (a'.map p).ofEq rfl z'.over
  obtain ⟨c, hc⟩ := TwoCells.exists_homMk_eq
    (Truncated.HomotopyCategory.homMk (V := (truncation 2).obj (animatedAlgebras k))
      ā.toTruncated ≫ Truncated.HomotopyCategory.homMk (discreteEdge φ).toTruncated)
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff ā (discreteEdge φ) c).2 hc.symm
  have key : ∀ {X v : (animatedAlgebras k) _⦋0⦌} {R : CommAlgCat.{u} k}
      (hv : v = discreteVertex R) (f : Edge X v),
      edgeMap (animatedAlgebras.piZero k) (f.ofEq rfl hv) ≫ (discreteRingIso R).hom =
        edgeMap (animatedAlgebras.piZero k) f ≫
          eqToHom (congrArg (fun a ↦ pointRing (animatedAlgebras.piZero k) (𝟙 _) a) hv) ≫
          (discreteRingIso R).hom := by
    intro X v R hv f
    subst hv
    rw [eqToHom_refl, Category.id_comp]
    exact congrArg (· ≫ _) (congrArg (edgeMap (animatedAlgebras.piZero k)) (Edge.ext rfl))
  have hπ : edgeMap (animatedAlgebras.piZero k) c = edgeMap (animatedAlgebras.piZero k) ā' := by
    rw [← edgeMap_comp _ t, ← cancel_mono (discreteRingIso z'.R).hom, Category.assoc,
      edgeMap_discreteEdge]
    refine Eq.trans ?_ (h.trans (key z'.over (a'.map p)).symm)
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ φ) (key z.over (a.map p))).trans (Category.assoc _ _ _))
  obtain ⟨τ⟩ := (TwoCells.nonempty_compStruct_iff ā (discreteEdge φ) ā').2
    (hc.symm.trans (edgeClass_eq_of_edgeMap_piZero_eq c ā' hπ))
  obtain ⟨σ, hσ₂, hσ₁, -⟩ := hp.exists_triangle a.edge a'.edge τ.simplex
    (a.src_eq.trans a'.src_eq.symm) τ.d₂ τ.d₁
  exact ⟨Edge.mk (P.δ 0 σ)
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) σ).symm.trans
      ((congrArg (P.δ 0) hσ₂).trans a.tgt_eq))
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl σ).symm.trans
      ((congrArg (P.δ 0) hσ₁).trans a'.tgt_eq))⟩

/-- **Common extensions.**  Two points over fields under one point at one prime map to a point
over a common field extension. -/
private theorem exists_common_field_point (hp : leftFibrations p) {y : P _⦋0⦌}
    {z z' : DiscretePoint p}
    (hz : IsField z.R) (hz' : IsField z'.R) (a : Edge y z.pt) (a' : Edge y z'.pt)
    (h : kernelPrime hz (pointMap (animatedAlgebras.piZero k) p a ≫ z.ringIso.hom) =
      kernelPrime hz' (pointMap (animatedAlgebras.piZero k) p a' ≫ z'.ringIso.hom)) :
    ∃ w : DiscretePoint p, IsField w.R ∧ Nonempty (Edge z.pt w.pt) ∧
      Nonempty (Edge z'.pt w.pt) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations hp
  obtain ⟨L, φ, φ', hL, e⟩ := exists_common_field hz hz' _ _ h
  obtain ⟨w, hw, d, hd⟩ := exists_edge_discretePoint hp z.pt (z.ringIso.hom ≫ φ)
  let w' : DiscretePoint p := ⟨w, L, hw⟩
  obtain ⟨g, ⟨t⟩⟩ := InfinityCat.exists_compStruct a d
  refine ⟨w', hL, ⟨d⟩, nonempty_edge_discretePoint hp (z' := w') a' g φ' ?_⟩
  rw [← pointMap_comp t, Category.assoc, hd, ← Category.assoc, ← e, Category.assoc]

variable {ι : Type (u + 1)} {u : ι → P _⦋0⦌}

/-- **The covered locus on fields.** -/
theorem mem_coveredLocus_iff_fields (hp : leftFibrations p) {y : P _⦋0⦌} :
    y ∈ coveredLocus (animatedAlgebras.piZero k) p u ↔
      ∀ z : DiscretePoint p, IsField z.R → Edge y z.pt → ∃ z' : DiscretePoint p, IsField z'.R ∧
        Nonempty (Edge z.pt z'.pt) ∧ ∃ i, Nonempty (Edge (u i) z'.pt) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations hp
  constructor
  · intro hy z hz e
    obtain ⟨i, w, f, d, r', hr'⟩ := hy (kernelPrime hz
      (pointMap (animatedAlgebras.piZero k) p e ≫ z.ringIso.hom))
    obtain ⟨w', g, hw', hw''⟩ := exists_field_point hp w r'
    obtain ⟨c, ⟨t⟩⟩ := InfinityCat.exists_compStruct f g
    obtain ⟨c', -⟩ := InfinityCat.exists_compStruct d g
    have hc : kernelPrime hw' (pointMap (animatedAlgebras.piZero k) p c ≫ w'.ringIso.hom) =
        kernelPrime hz (pointMap (animatedAlgebras.piZero k) p e ≫ z.ringIso.hom) := by
      rw [← pointMap_comp t, Category.assoc, kernelPrime_comp, kernelPrime_comp, hw'', hr']
    obtain ⟨v, hv, hzv, ⟨hwv⟩⟩ := exists_common_field_point hp hz hw' e c hc.symm
    obtain ⟨c'', -⟩ := InfinityCat.exists_compStruct c' hwv
    exact ⟨v, hv, hzv, i, ⟨c''⟩⟩
  · intro h r
    obtain ⟨z, e, hz, hr⟩ := exists_field_point hp y r
    obtain ⟨z', hz', ⟨e'⟩, i, ⟨d⟩⟩ := h z hz e
    obtain ⟨c, ⟨t⟩⟩ := InfinityCat.exists_compStruct e e'
    exact ⟨i, z'.pt, c, d, mem_range_pointMap_comp (animatedAlgebras.piZero k) p t (hr _)
      ⟨kernelPrime hz' z'.ringIso.hom, rfl⟩⟩

/-- A point is covered when its primes lie over primes at which a point under it is seen along
edges to points under members of the family. -/
theorem mem_coveredLocus_of_edge (hp : leftFibrations p) {x y : P _⦋0⦌} (d : Edge x y)
    (hd : ∀ r : PrimeSpectrum (pointRing (animatedAlgebras.piZero k) p y),
      ∃ (i : ι) (z : P _⦋0⦌) (e : Edge x z) (_ : Edge (u i) z),
        PrimeSpectrum.comap (pointMap (animatedAlgebras.piZero k) p d).hom.toRingHom r ∈
          Set.range (PrimeSpectrum.comap
            (pointMap (animatedAlgebras.piZero k) p e).hom.toRingHom)) :
    y ∈ coveredLocus (animatedAlgebras.piZero k) p u := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations hp
  refine (mem_coveredLocus_iff_fields hp).2 fun z hz a ↦ ?_
  obtain ⟨c, ⟨t⟩⟩ := InfinityCat.exists_compStruct d a
  obtain ⟨i, w, e, b, r', hr'⟩ := hd (kernelPrime hz
    (pointMap (animatedAlgebras.piZero k) p a ≫ z.ringIso.hom))
  obtain ⟨w', g, hw', hw''⟩ := exists_field_point hp w r'
  obtain ⟨c', ⟨t'⟩⟩ := InfinityCat.exists_compStruct e g
  obtain ⟨b', -⟩ := InfinityCat.exists_compStruct b g
  have hc : kernelPrime hw' (pointMap (animatedAlgebras.piZero k) p c' ≫ w'.ringIso.hom) =
      kernelPrime hz (pointMap (animatedAlgebras.piZero k) p c ≫ z.ringIso.hom) := by
    rw [← pointMap_comp t', ← pointMap_comp t, Category.assoc, Category.assoc, kernelPrime_comp,
      kernelPrime_comp, hw'', hr', ← kernelPrime_comp]
  obtain ⟨v, hv, hzv, ⟨hwv⟩⟩ := exists_common_field_point hp hz hw' c c' hc.symm
  obtain ⟨b'', -⟩ := InfinityCat.exists_compStruct b' hwv
  exact ⟨v, hv, hzv, i, ⟨b''⟩⟩

/-- The covered locus contains the targets of edges out of it. -/
theorem coveredLocus_forward (hp : leftFibrations p) {x y : P _⦋0⦌} (d : Edge x y)
    (hx : x ∈ coveredLocus (animatedAlgebras.piZero k) p u) :
    y ∈ coveredLocus (animatedAlgebras.piZero k) p u := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations hp
  refine (mem_coveredLocus_iff_fields hp).2 fun z hz e ↦ ?_
  obtain ⟨c, -⟩ := InfinityCat.exists_compStruct d e
  exact (mem_coveredLocus_iff_fields hp).1 hx z hz c

/-- The family lies in its covered locus. -/
theorem apply_mem_coveredLocus (hp : leftFibrations p) (i : ι) :
    u i ∈ coveredLocus (animatedAlgebras.piZero k) p u :=
  (mem_coveredLocus_iff_fields hp).2 fun z hz e ↦ ⟨z, hz, ⟨Edge.id _⟩, i, ⟨e⟩⟩

end Fields

section Stack

/-- A part local for joint surjectivity on spectra contains a cone with its diagram in it. -/
private theorem mem_of_descentCone (c : DescentCone k) {W : SSet.{u + 1}}
    {q : W ⟶ animatedAlgebras k} (f : c.cone.left ⟶ W) (hf : f ≫ q = c.cone.hom)
    {P : Set (W _⦋0⦌)} (hP : IsCoverDetected (animatedAlgebras.piZero k) q P)
    (h : ∀ t, f.app _ (c.inclusion.left.app _ t) ∈ P) (t : c.cone.left _⦋0⦌) :
    f.app _ t ∈ P := by
  suffices key : (∃ t', t = c.inclusion.left.app _ t') ∨
      ∀ p : PrimeSpectrum (pointRing (animatedAlgebras.piZero k) c.cone.hom t),
        ∃ (t₁ : c.cone.left _⦋0⦌) (e : Edge t t₁), (∃ t', t₁ = c.inclusion.left.app _ t') ∧
          p ∈ Set.range (PrimeSpectrum.comap
            (pointMap (animatedAlgebras.piZero k) c.cone.hom e).hom.toRingHom) by
    have main : ∀ (g : c.cone.left ⟶ animatedAlgebras k), f ≫ q = g →
        (∀ p : PrimeSpectrum (pointRing (animatedAlgebras.piZero k) g t),
          ∃ (t₁ : c.cone.left _⦋0⦌) (e : Edge t t₁), (∃ t', t₁ = c.inclusion.left.app _ t') ∧
            p ∈ Set.range (PrimeSpectrum.comap
              (pointMap (animatedAlgebras.piZero k) g e).hom.toRingHom)) →
        f.app _ t ∈ P := by
      rintro g rfl hg
      refine hP _ fun p ↦ ?_
      obtain ⟨t₁, e, ⟨t', rfl⟩, he⟩ := hg p
      exact ⟨_, e.map f, h t', he⟩
    rcases key with ⟨t', rfl⟩ | key
    · exact h t'
    · exact main _ hf key
  clear h hP hf f
  rcases c with ⟨n, F, hF⟩ | ⟨A, B, f, Z, hZ⟩
  · have leg : ∀ i : ULift.{u + 1} (Fin n),
        ∃ t', nerveEquiv.symm (op (WithTerminal.incl.obj (Discrete.mk i) : ProductShape.{u} n)) =
          (nerveMap (WithTerminal.incl (C := Discrete (ULift.{u + 1} (Fin n)))).op).app
            (op ⦋0⦌) t' :=
      fun i ↦ ⟨nerveEquiv.symm (op (Discrete.mk i)), nerveEquiv.injective rfl⟩
    obtain ⟨⟨v⟩, rfl⟩ := nerveEquiv.symm.surjective t
    cases v with
    | of i => exact Or.inl (leg i.as)
    | star =>
      refine Or.inr fun p ↦ ?_
      obtain ⟨i, q', hq⟩ := exists_comap_eq_of_bijective_components
        (fun i : Fin n => nerve.homEquiv ((productLeg F ⟨i⟩).map (animatedAlgebras.piZero k)))
        (animatedAlgebras.bijective_piZero_productLeg hF) p
      exact ⟨_, nerve.edgeMk (Quiver.Hom.op ((productShapeCofan.{u} n).inj ⟨i⟩)), leg ⟨i⟩, q', hq⟩
  · have lev : ∀ m : SimplexCategory, ∃ t',
        nerveEquiv.symm (AsSmall.up.obj (WithInitial.of m : AugmentedSimplexCategory)) =
          cosimplicialInclusion.app (op ⦋0⦌) t' :=
      fun m ↦ ⟨nerveEquiv.symm (AsSmall.up.obj m), nerveEquiv.injective rfl⟩
    obtain ⟨⟨v⟩, rfl⟩ := nerveEquiv.symm.surjective t
    cases v with
    | of m => exact Or.inl (lev m)
    | star =>
      refine Or.inr fun p ↦ ?_
      let a := augmentationEdge (AsSmall.up.{0, 0, u + 1}.obj (WithInitial.of ⦋0⦌))
      have key : ∀ {Y : SSet.{u + 1}} {q : Y ⟶ animatedAlgebras k} {x y : Y _⦋0⦌}
          (e : SSet.Edge x y), animatedAlgebras.IsFaithfullyFlat (e.map q).edge →
            (pointMap (animatedAlgebras.piZero k) q e).hom.toRingHom.FaithfullyFlat :=
        fun e he =>
          have key' : ∀ (π : animatedAlgebras k ⟶ nerve (CommAlgCat.{u} k)),
              (nerve.homEquiv ((e.map _).map π)).hom.toRingHom.FaithfullyFlat →
                (pointMap π _ e).hom.toRingHom.FaithfullyFlat := fun _ h => h
          key' _ ((animatedAlgebras.homEquiv_map_piZero_iff
            RingHom.FaithfullyFlat.respectsIso (e.map _)).2 he.2)
      obtain ⟨q', hq⟩ := (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.1
        (key a (augmentationEdge_mem_etaleCoverings f.1 ⟨f.2.1, f.2.2⟩ Z hZ).2)).2 p
      exact ⟨_, a, lev ⦋0⦌, q', hq⟩

/-- **Parts of derived stacks local for joint surjectivity on spectra are derived stacks**, when
they contain the targets of edges out of them. -/
theorem isDerivedStack_of_isCoverDetected {W : Over (animatedAlgebras k)} (hW : IsDerivedStack W)
    {P : Set (W.left _⦋0⦌)} (hfwd : ∀ x y, Edge x y → x ∈ P → y ∈ P)
    (hP : IsCoverDetected (animatedAlgebras.piZero k) W.hom P) :
    IsDerivedStack (Over.mk ((InfinityCat.fullSubcomplex W.left P).ι ≫ W.hom)) :=
  isDerivedStack_fullSubcomplex hW P hfwd fun c f h ↦
    mem_of_descentCone c f.left (Over.w f) hP h

end Stack

end LanglandsSpectral

end
