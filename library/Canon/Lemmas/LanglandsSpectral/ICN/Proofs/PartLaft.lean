import Canon.Lemmas.DerivedGeometry.Laft.FibreProduct
import Canon.Lemmas.DerivedGeometry.Laft.UnderPrestack
import Canon.Lemmas.DerivedGeometry.MappingPrestack.ZariskiGluing
import Canon.Lemmas.DerivedGeometry.Postnikov.SchemeLocality.OpenAt
import Canon.Lemmas.DerivedGeometry.SmoothPointFiniteness
import Canon.Lemmas.LanglandsSpectral.ICN.CoveredColimits
import Canon.Lemmas.LanglandsSpectral.ICN.CoveredPart
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.ComponentsColimit

/-!
# Zariski open parts of prestacks locally almost of finite type

The stages of a Postnikov tower have the spectrum of the algebra, and an open set at a stage of a
filtered colimit of algebras that contains the image of the spectrum of the colimit contains that
of a later stage.  So a Zariski open part of a prestack locally almost of finite type is one too.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.2, 1.7.

## Main results

* `LanglandsSpectral.isConvergent_part`
* `LanglandsSpectral.preservesFilteredColimitsOfTruncated_part`
* `LanglandsSpectral.isLocallyAlmostOfFiniteType_part`
* `LanglandsSpectral.isLocallyAlmostOfFiniteType_coveredPart`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite SSet
open DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.animatedAlgebras InfinityCat

noncomputable section

namespace LanglandsSpectral

section

variable {k : Type u} [CommRing k] {B Y Y' : SSet.{u + 1}} (π : B ⟶ nerve (CommAlgCat.{u} k))

/-- A bijective map of the chain of an edge is a bijective map along the edge. -/
theorem bijective_edgeMap {a b : B _⦋0⦌} (e : SSet.Edge a b)
    (hb : Function.Bijective ((show ComposableArrows (CommAlgCat.{u} k) 1 from
      π.app (op ⦋1⦌) e.edge).map (homOfLE (Fin.zero_le (1 : Fin 2)))).hom) :
    Function.Bijective (edgeMap π e).hom :=
  ((bijective_eqToHom _).comp hb).comp (bijective_eqToHom _)

/-- A point and an edge of the base under it: what a set of primes contains along one, its
transport contains along the other. -/
theorem range_pointMap_subset_iff {q : Y ⟶ B} {g g' : Y _⦋0⦌} (F : SSet.Edge g g') {s t : B _⦋0⦌}
    (e : SSet.Edge s t) (he : q.app _ F.edge = e.edge) (hs : q.app _ g = s)
    (U : TopologicalSpace.Opens (PrimeSpectrum (pointRing π q g))) :
    Set.range (PrimeSpectrum.comap (pointMap π q F).hom.toRingHom) ⊆ (U : Set _) ↔
      seenPrimes π e ⊆
        ((congrArg (fun v => pointRing π (𝟙 B) v) hs) ▸ U :
          TopologicalSpace.Opens (PrimeSpectrum (pointRing π (𝟙 B) s))) := by
  subst hs
  obtain rfl : q.app _ g' = t :=
    (F.map q).tgt_eq.symm.trans ((congrArg (B.δ 0) he).trans e.tgt_eq)
  obtain rfl : F.map q = e := SSet.Edge.ext he
  rfl

end

variable {k : Type u} [CommRing k] {D : Prestack k} {P : Set (D.points _⦋0⦌)}

/-- A Zariski open is local for joint surjectivity on spectra. -/
theorem isCoverDetected_of_isZariskiOpen
    (hP : IsZariskiOpen (animatedAlgebras.piZero k) D.proj P) :
    IsCoverDetected (animatedAlgebras.piZero k) D.proj P := fun x h ↦
  (mem_iff_openAt_eq_univ (W := D.obj) hP).2 fun q ↦ by
    obtain ⟨y, e, hy, hq⟩ := h q
    exact (mem_iff_range_subset_openAt (W := D.obj) hP e).1 hy hq

variable (hfwd : ∀ a b, SSet.Edge a b → a ∈ P → b ∈ P)

/-- **Parts of convergent prestacks seen on spectra are convergent.** -/
theorem isConvergent_part (hD : IsConvergent D)
    (hP : IsCoverDetected (animatedAlgebras.piZero k) D.proj P) :
    IsConvergent (⟨fullPart D.obj P, leftFibrations_fullPart D.property hfwd⟩ : Prestack k) := by
  intro T hT
  have : (AsSmall.down ⋙ WithInitial.incl ⋙ AsSmall.up :
      AsSmall.{u + 1} ℕᵒᵖ ⥤ AsSmall.{u + 1} (WithInitial ℕᵒᵖ)).Faithful :=
    ⟨fun {_ _} _ _ h => ULift.ext _ _ (WithInitial.incl.map_injective (congrArg ULift.down h))⟩
  have : Mono (animatedAlgebras.towerInclusion.{u}) :=
    mono_nerveMap_of_injective _ fun _ _ h =>
      ULift.ext _ _ (WithInitial.of.inj (congrArg ULift.down h))
  let i : Over.mk (towerInclusion ≫ T) ⟶ Over.mk T := Over.homMk towerInclusion rfl
  have : Mono i.left := ‹Mono (animatedAlgebras.towerInclusion.{u})›
  refine SSet.isLocalAlong_of_restricts (leftFibrations_fullPart D.property hfwd)
    (SSet.restricts_fullSubcomplex i P
      ((SSet.isLocalAlong_iff_restricts _ D.property).1 (hD T hT)) fun b hb v ↦ ?_)
  obtain ⟨⟨w⟩, rfl⟩ := nerveEquiv.symm.surjective v
  have lev : ∀ m : ℕᵒᵖ, ∃ t,
      nerveEquiv.symm (AsSmall.up.obj (WithInitial.of m : WithInitial ℕᵒᵖ)) =
        towerInclusion.{u}.app (op ⦋0⦌) t :=
    fun m ↦ ⟨nerveEquiv.symm (AsSmall.up.obj m), nerveEquiv.injective rfl⟩
  cases w with
  | of m =>
    obtain ⟨t, ht⟩ := lev m
    exact (congrArg (fun z => b.left.app (op ⦋0⦌) z ∈ P) ht).mpr (hb t)
  | star =>
    obtain ⟨t, ht⟩ := lev (op 0)
    let ε := nerve.edgeMk ((AsSmall.up.{0, 0, u + 1} (C := WithInitial ℕᵒᵖ)).map
      (WithInitial.homTo (op 0)))
    let e := ε.map b.left
    refine hP.mem_of_surjective e ?_ ((congrArg (fun z => b.left.app (op ⦋0⦌) z ∈ P) ht).mpr (hb t))
    have he : D.proj.app _ e.edge = T.app _ (towerEdge 0) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w b) _) ε.edge
    have key : ∀ σ, σ = T.app _ (towerEdge 0) →
        Function.Bijective ((piZeroChain σ).map (homOfLE (Fin.zero_le (1 : Fin 2)))).hom := by
      rintro _ rfl
      exact bijective_piZeroChain_map _ _ ((hT 0).2 0 le_rfl)
    have hb' := bijective_edgeMap (piZero k) (e.map D.proj) (key _ he)
    let ψ := RingEquiv.ofBijective (edgeMap (piZero k) (e.map D.proj)).hom.toRingHom hb'
    intro q
    refine ⟨PrimeSpectrum.comap ψ.symm.toRingHom q,
      (PrimeSpectrum.comap_comp_apply _ _ q).symm.trans ?_⟩
    refine (congrArg (fun φ => PrimeSpectrum.comap φ q) (?_ : _ = RingHom.id _)).trans
      (PrimeSpectrum.ext rfl)
    exact RingHom.ext fun x => ψ.symm_apply_apply x

/-- An ideal at a stage of a filtered colimit of rings that generates the unit ideal in the colimit
does so at a later stage. -/
private theorem exists_stage_ideal_map_eq_top {C : Type*} [Category C] [IsFiltered C]
    {R : C → Type*} [∀ b, CommRing (R b)] {S : Type*} [CommRing S]
    (φ : ∀ ⦃b c : C⦄, (b ⟶ c) → (R b →+* R c)) (ψ : ∀ b : C, R b →+* S)
    (hφ : ∀ ⦃b c d : C⦄ (f : b ⟶ c) (g : c ⟶ d) (z : R b), φ g (φ f z) = φ (f ≫ g) z)
    (hψ : ∀ ⦃b c : C⦄ (f : b ⟶ c) (z : R b), ψ c (φ f z) = ψ b z)
    (hs : ∀ s : S, ∃ (b : C) (d : R b), ψ b d = s)
    (he : ∀ ⦃b : C⦄ (d d' : R b), ψ b d = ψ b d' → ∃ (c : C) (f : b ⟶ c), φ f d = φ f d')
    {a : C} (I : Ideal (R a)) (hI : I.map (ψ a) = ⊤) :
    ∃ (b : C) (f : a ⟶ b), I.map (φ f) = ⊤ := by
  have hmap : ∀ ⦃b c : C⦄ (f : a ⟶ b) (g : b ⟶ c) (y : R b), y ∈ I.map (φ f) →
      φ g y ∈ I.map (φ (f ≫ g)) := fun b c f g y hy => by
    have hc : (φ g).comp (φ f) = φ (f ≫ g) := RingHom.ext (hφ f g)
    have hm := Ideal.mem_map_of_mem (φ g) hy
    rwa [Ideal.map_map, hc] at hm
  have key : ∀ z ∈ I.map (ψ a), ∃ (b : C) (f : a ⟶ b), ∃ y ∈ I.map (φ f), ψ b y = z := by
    intro z hz
    have hz' : z ∈ Submodule.span S (ψ a '' (I : Set (R a))) := hz
    refine Submodule.span_induction
      (p := fun z _ => ∃ (b : C) (f : a ⟶ b), ∃ y ∈ I.map (φ f), ψ b y = z) ?_ ?_ ?_ ?_ hz'
    · rintro _ ⟨i, hi, rfl⟩
      exact ⟨a, 𝟙 a, φ (𝟙 a) i, Ideal.mem_map_of_mem _ hi, hψ _ _⟩
    · exact ⟨a, 𝟙 a, 0, zero_mem _, map_zero _⟩
    · rintro _ _ _ _ ⟨b, f, y, hy, rfl⟩ ⟨c, g, w, hw, rfl⟩
      obtain ⟨d, p, q, hpq⟩ := IsFiltered.span f g
      refine ⟨d, f ≫ p, φ p y + φ q w,
        add_mem (hmap f p y hy) (by rw [hpq]; exact hmap g q w hw), ?_⟩
      rw [map_add, hψ, hψ]
    · rintro s _ _ ⟨b, f, y, hy, rfl⟩
      obtain ⟨c, t, rfl⟩ := hs s
      refine ⟨IsFiltered.max b c, f ≫ IsFiltered.leftToMax b c,
        φ (IsFiltered.rightToMax b c) t * φ (IsFiltered.leftToMax b c) y,
        Ideal.mul_mem_left _ _ (hmap f _ y hy), ?_⟩
      rw [map_mul, hψ, hψ, smul_eq_mul]
  obtain ⟨b, f, y, hy, hy1⟩ := key 1 ((Ideal.eq_top_iff_one _).1 hI)
  obtain ⟨c, g, hg⟩ := he y 1 (hy1.trans (map_one _).symm)
  refine ⟨c, f ≫ g, (Ideal.eq_top_iff_one _).2 ?_⟩
  have hm := hmap f g y hy
  rwa [hg, map_one] at hm

/-- An ideal at a stage of a filtered colimit of algebras that generates the unit ideal in the
colimit does so at a later stage. -/
private theorem exists_stage_ideal_map_hom_eq_top {C : Type*} [Category C] [IsFiltered C]
    {R : C → CommAlgCat.{u} k} {S : CommAlgCat.{u} k}
    (φ : ∀ ⦃b c : C⦄, (b ⟶ c) → (R b ⟶ R c)) (ψ : ∀ b : C, R b ⟶ S)
    (hφ : ∀ ⦃b c d : C⦄ (f : b ⟶ c) (g : c ⟶ d), φ f ≫ φ g = φ (f ≫ g))
    (hψ : ∀ ⦃b c : C⦄ (f : b ⟶ c), φ f ≫ ψ c = ψ b)
    (hs : ∀ s : S, ∃ (b : C) (d : R b), (ψ b).hom d = s)
    (he : ∀ ⦃b : C⦄ (d d' : R b), (ψ b).hom d = (ψ b).hom d' →
      ∃ (c : C) (f : b ⟶ c), (φ f).hom d = (φ f).hom d')
    {a : C} (I : Ideal (R a)) (hI : I.map (ψ a).hom.toRingHom = ⊤) :
    ∃ (b : C) (f : a ⟶ b), I.map (φ f).hom.toRingHom = ⊤ :=
  exists_stage_ideal_map_eq_top (R := fun b => R b) (S := S)
    (fun _ _ f => (φ f).hom.toRingHom) (fun b => (ψ b).hom.toRingHom)
    (fun b _ d f g z => congrArg (fun l : R b ⟶ R d => l.hom z) (hφ f g))
    (fun b _ f z => congrArg (fun l : R b ⟶ S => l.hom z) (hψ f)) hs he I hI

/-- Chains of one map are equal if their maps are. -/
private theorem chain_ext_heq {C : Type*} [Category C] {F G : ComposableArrows C 1}
    (l : F.left = G.left) (r : F.right = G.right) (w : F.hom ≍ G.hom) : F = G :=
  ComposableArrows.ext₁ l r ((conj_eqToHom_iff_heq _ _ l r).2 w)

/-- Simplices of a cylinder are equal if their two parts are. -/
private theorem cylinder_simplex_ext {K : SSet.{u + 1}} {n : ℕ}
    {p q : K _⦋n⦌ × (Δ[1] : SSet.{u + 1}) _⦋n⦌} (h₁ : p.1 = q.1)
    (h₂ : ∀ i : Fin (n + 1), (stdSimplex.objEquiv p.2).toOrderHom i =
      (stdSimplex.objEquiv q.2).toOrderHom i) : p = q :=
  Prod.ext h₁ (stdSimplex.objEquiv.injective
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext h₂))))

/-- The maps of components along the edges of a triangle compose. -/
private theorem edgeMap_comp_of_compStruct {p q r : (animatedAlgebras k) _⦋0⦌} {s : SSet.Edge p q}
    {t : SSet.Edge q r} {w : SSet.Edge p r} (c : SSet.Edge.CompStruct s t w) :
    edgeMap (piZero k) s ≫ edgeMap (piZero k) t = edgeMap (piZero k) w :=
  AffineOpenPoints.pointMap_comp (piZero k) (𝟙 (animatedAlgebras k)) c

/-- The maps of components between the stages of a family compose. -/
private theorem edgeMap_stage_comp {J : Type u} [SmallCategory J]
    (h : nerve (AsSmall.{u + 1} J) ⊗ Δ[1] ⟶ animatedAlgebras k) {a b c : AsSmall.{u + 1} J}
    (f : a ⟶ b) (g : b ⟶ c) :
    edgeMap (piZero k) ((nerve.edgeMk f).map (ι₀ ≫ h)) ≫
      edgeMap (piZero k) ((nerve.edgeMk g).map (ι₀ ≫ h)) =
        edgeMap (piZero k) ((nerve.edgeMk (f ≫ g)).map (ι₀ ≫ h)) := by
  let s : SSet.Edge.CompStruct (nerve.edgeMk f) (nerve.edgeMk g) (nerve.edgeMk (f ≫ g)) :=
    SSet.Edge.CompStruct.mk (ComposableArrows.mk₂ f g)
      (d₂ := chain_ext_heq (C := AsSmall.{u + 1} J) rfl rfl HEq.rfl)
      (d₀ := chain_ext_heq (C := AsSmall.{u + 1} J) rfl rfl HEq.rfl)
      (d₁ := chain_ext_heq (C := AsSmall.{u + 1} J) rfl rfl HEq.rfl)
  exact edgeMap_comp_of_compStruct (s.map (ι₀ ≫ h))

/-- The maps of components from the stages to the colimit are compatible. -/
private theorem edgeMap_stage_comp_leg {J : Type u} [SmallCategory J]
    {h : nerve (AsSmall.{u + 1} J) ⊗ Δ[1] ⟶ animatedAlgebras k}
    {x : (animatedAlgebras k) _⦋0⦌} (hh : InfinityCat.IsColimitCocone h x)
    {a b : AsSmall.{u + 1} J} (f : a ⟶ b) :
    edgeMap (piZero k) ((nerve.edgeMk f).map (ι₀ ≫ h)) ≫
      edgeMap (piZero k) (cylinderLeg h hh.1 (nerveEquiv.symm b)) =
        edgeMap (piZero k) (cylinderLeg h hh.1 (nerveEquiv.symm a)) := by
  let K : SSet.{u + 1} := nerve (AsSmall.{u + 1} J)
  let X : SSet.{u + 1} := K ⊗ Δ[1]
  let F : K _⦋1⦌ := (nerve.edgeMk f).edge
  let i₁ : (Δ[1] : SSet.{u + 1}) _⦋1⦌ := stdSimplex.objEquiv.symm (𝟙 _)
  let m : X _⦋1⦌ := (F, i₁)
  let l : AsSmall.{u + 1} J → X _⦋1⦌ := fun c => (K.σ (n := 0) 0 (nerveEquiv.symm c), i₁)
  let τ₁ : X _⦋2⦌ := (K.σ (n := 1) 1 F, (Δ[1] : SSet.{u + 1}).σ (n := 1) 0 i₁)
  let τ₂ : X _⦋2⦌ := (K.σ (n := 1) 0 F, (Δ[1] : SSet.{u + 1}).σ (n := 1) 1 i₁)
  have nat : ∀ (n : ℕ) (i : Fin (n + 2)) (τ : X _⦋n + 1⦌),
      (animatedAlgebras k).δ i (h.app (op ⦋n + 1⦌) τ) = h.app (op ⦋n⦌) (X.δ i τ) :=
    fun n i τ => (ConcreteCategory.congr_hom (h.naturality (SimplexCategory.δ i).op) τ).symm
  have hleg : ∀ c : AsSmall.{u + 1} J,
      (cylinderLeg h hh.1 (nerveEquiv.symm c)).edge = h.app (op ⦋1⦌) (l c) := fun c => by
    first
    | rfl
    | exact congrArg (fun z => h.app (op ⦋1⦌) z) (cylinder_simplex_ext (K := K) (n := 1)
        (chain_ext_heq (C := AsSmall.{u + 1} J) rfl rfl HEq.rfl)
        (fun i => by fin_cases i <;> rfl))
  have m₁ : X.δ (n := 0) 1 m = (ι₀ : K ⟶ K ⊗ Δ[1]).app (op ⦋0⦌) (nerveEquiv.symm a) :=
    cylinder_simplex_ext (K := K) (n := 0) (ComposableArrows.ext₀ rfl)
      (fun i => by fin_cases i; rfl)
  have m₀ : X.δ (n := 0) 0 m = X.δ (n := 0) 0 (l b) :=
    cylinder_simplex_ext (K := K) (n := 0) (ComposableArrows.ext₀ rfl)
      (fun i => by fin_cases i; rfl)
  have a₂ : X.δ (n := 1) 2 τ₁ = (ι₀ : K ⟶ K ⊗ Δ[1]).app (op ⦋1⦌) F :=
    cylinder_simplex_ext (K := K) (n := 1)
      (chain_ext_heq (C := AsSmall.{u + 1} J) rfl rfl HEq.rfl) (fun i => by fin_cases i <;> rfl)
  have a₀ : X.δ (n := 1) 0 τ₁ = l b :=
    cylinder_simplex_ext (K := K) (n := 1)
      (chain_ext_heq (C := AsSmall.{u + 1} J) rfl rfl HEq.rfl) (fun i => by fin_cases i <;> rfl)
  have a₁ : X.δ (n := 1) 1 τ₁ = m :=
    cylinder_simplex_ext (K := K) (n := 1)
      (chain_ext_heq (C := AsSmall.{u + 1} J) rfl rfl HEq.rfl) (fun i => by fin_cases i <;> rfl)
  have b₂ : X.δ (n := 1) 2 τ₂ = l a :=
    cylinder_simplex_ext (K := K) (n := 1)
      (chain_ext_heq (C := AsSmall.{u + 1} J) rfl rfl HEq.rfl) (fun i => by fin_cases i <;> rfl)
  have b₀ : X.δ (n := 1) 0 τ₂ = (ι₁ : K ⟶ K ⊗ Δ[1]).app (op ⦋1⦌) F :=
    cylinder_simplex_ext (K := K) (n := 1)
      (chain_ext_heq (C := AsSmall.{u + 1} J) rfl rfl HEq.rfl) (fun i => by fin_cases i <;> rfl)
  have b₁ : X.δ (n := 1) 1 τ₂ = m :=
    cylinder_simplex_ext (K := K) (n := 1)
      (chain_ext_heq (C := AsSmall.{u + 1} J) rfl rfl HEq.rfl) (fun i => by fin_cases i <;> rfl)
  have hx : h.app (op ⦋1⦌) ((ι₁ : K ⟶ K ⊗ Δ[1]).app (op ⦋1⦌) F) =
      (animatedAlgebras k).σ (n := 0) 0 x :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hh.1 (op ⦋1⦌)) F).trans
      (congrArg (fun θ : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ => (animatedAlgebras k).map θ.op x)
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
          (funext fun _ => Subsingleton.elim (α := Fin 1) _ _))))
  let d : SSet.Edge ((ι₀ ≫ h).app (op ⦋0⦌) (nerveEquiv.symm a)) x :=
    SSet.Edge.mk (h.app (op ⦋1⦌) m)
      ((nat 0 1 m).trans (congrArg (fun z => h.app (op ⦋0⦌) z) m₁))
      ((nat 0 0 m).trans ((congrArg (fun z => h.app (op ⦋0⦌) z) m₀).trans
        ((nat 0 0 (l b)).symm.trans ((congrArg ((animatedAlgebras k).δ 0) (hleg b).symm).trans
          (cylinderLeg h hh.1 (nerveEquiv.symm b)).tgt_eq))))
  let s₁ : SSet.Edge.CompStruct ((nerve.edgeMk f).map (ι₀ ≫ h))
      (cylinderLeg h hh.1 (nerveEquiv.symm b)) d :=
    SSet.Edge.CompStruct.mk (h.app (op ⦋2⦌) τ₁)
      (d₂ := (nat 1 2 τ₁).trans (congrArg (fun z => h.app (op ⦋1⦌) z) a₂))
      (d₀ := (nat 1 0 τ₁).trans ((congrArg (fun z => h.app (op ⦋1⦌) z) a₀).trans (hleg b).symm))
      (d₁ := (nat 1 1 τ₁).trans (congrArg (fun z => h.app (op ⦋1⦌) z) a₁))
  let s₂ : SSet.Edge.CompStruct (cylinderLeg h hh.1 (nerveEquiv.symm a)) (SSet.Edge.id x) d :=
    SSet.Edge.CompStruct.mk (h.app (op ⦋2⦌) τ₂)
      (d₂ := (nat 1 2 τ₂).trans ((congrArg (fun z => h.app (op ⦋1⦌) z) b₂).trans (hleg a).symm))
      (d₀ := (nat 1 0 τ₂).trans ((congrArg (fun z => h.app (op ⦋1⦌) z) b₀).trans hx))
      (d₁ := (nat 1 1 τ₂).trans (congrArg (fun z => h.app (op ⦋1⦌) z) b₁))
  exact (edgeMap_comp_of_compStruct s₁).trans ((edgeMap_comp_of_compStruct s₂).symm.trans
    (edgeMap_comp_of_compStruct (SSet.Edge.CompStruct.compId _)))

/-- Components at a stage with one image in a filtered colimit of spaces have one image at a
later stage. -/
private theorem exists_component_eq_later {J : Type u} [SmallCategory J] [IsFiltered J]
    {h : nerve (AsSmall.{u + 1} J) ⊗ Δ[1] ⟶ SSet.infinityCategoryOfSpaces.{u}}
    {x : SSet.infinityCategoryOfSpaces.{u} _⦋0⦌} (hh : InfinityCat.IsColimitCocone h x)
    {a : AsSmall.{u + 1} J}
    (d d' : nerveEquiv (InfinityCat.componentsMap.app _
      ((ι₀ ≫ h).app (op ⦋0⦌) (nerveEquiv.symm a))))
    (hd : nerve.homEquiv ((cylinderLeg h hh.1 (nerveEquiv.symm a)).map
      InfinityCat.componentsMap) d =
      nerve.homEquiv ((cylinderLeg h hh.1 (nerveEquiv.symm a)).map InfinityCat.componentsMap) d') :
    ∃ (b : AsSmall.{u + 1} J) (f : a ⟶ b),
      nerve.homEquiv (((nerve.edgeMk f).map (ι₀ ≫ h)).map InfinityCat.componentsMap) d =
        nerve.homEquiv (((nerve.edgeMk f).map (ι₀ ≫ h)).map InfinityCat.componentsMap) d' := by
  have := small_nerve_asSmall J
  have := IsFiltered.of_equivalence (AsSmall.equiv.{u, u, u + 1} (C := J))
  let cst := constantClasses (sphere.{u} 0)
  let ev := evaluateClasses (basePoint.{u} 0)
  have hc := fun {z w : SSet.infinityCategoryOfSpaces.{u} _⦋0⦌} (ε : SSet.Edge z w) =>
    app_homEquiv_map isConstantOnEdges_componentsFunctor
      (isConstantOnEdges_homotopyClassesFunctor _) cst ε
  obtain ⟨b, f, hbf⟩ := exists_class_eq_later (S := sphere.{u} 0) hh (cst.app _ d) (cst.app _ d')
    ((hc _ d).trans ((congrArg _ hd).trans (hc _ d').symm))
  refine ⟨b, f, ?_⟩
  have hev := congrArg (ev.app _) ((hc _ d).symm.trans (hbf.trans (hc _ d')))
  exact (DiscreteValues.evaluateClass_constantClass _ _).symm.trans
    (hev.trans (DiscreteValues.evaluateClass_constantClass _ _))

/-- Components at a stage with one image in a filtered colimit that a map to spaces preserves have
one image at a later stage. -/
private theorem exists_component_comp_eq_later {J : Type u} [SmallCategory J] [IsFiltered J]
    {A : SSet.{u + 1}} {T : A ⟶ SSet.infinityCategoryOfSpaces.{u}}
    {h : nerve (AsSmall.{u + 1} J) ⊗ Δ[1] ⟶ A} {x : A _⦋0⦌}
    (hh : InfinityCat.IsColimitCocone h x)
    (hT : InfinityCat.IsColimitCocone (h ≫ T) (T.app (op ⦋0⦌) x)) {a : AsSmall.{u + 1} J}
    (d d' : nerveEquiv (InfinityCat.componentsMap.app _
      (T.app (op ⦋0⦌) ((ι₀ ≫ h).app (op ⦋0⦌) (nerveEquiv.symm a)))))
    (hd : nerve.homEquiv (((cylinderLeg h hh.1 (nerveEquiv.symm a)).map T).map
      InfinityCat.componentsMap) d =
      nerve.homEquiv (((cylinderLeg h hh.1 (nerveEquiv.symm a)).map T).map
        InfinityCat.componentsMap) d') :
    ∃ (b : AsSmall.{u + 1} J) (f : a ⟶ b),
      nerve.homEquiv ((((nerve.edgeMk f).map (ι₀ ≫ h)).map T).map InfinityCat.componentsMap) d =
        nerve.homEquiv ((((nerve.edgeMk f).map (ι₀ ≫ h)).map T).map
          InfinityCat.componentsMap) d' :=
  exists_component_eq_later hT (a := a) d d' hd

/-- Elements are equal if and only if the same elements of another type are. -/
private theorem eq_iff_eq_of_heq {α β : Type u} {x x' : α} {y y' : β} (h : x ≍ y) (h' : x' ≍ y') :
    x = x' ↔ y = y' := by
  cases h
  cases h'
  exact Iff.rfl

set_option maxHeartbeats 1000000 in
/-- Elements at a stage with one image in the colimit have one image at a later stage. -/
private theorem exists_piZero_eq_later {J : Type u} [SmallCategory J] [IsFiltered J]
    {h : nerve (AsSmall.{u + 1} J) ⊗ Δ[1] ⟶ animatedAlgebras k}
    {x : (animatedAlgebras k) _⦋0⦌} (hh : InfinityCat.IsColimitCocone h x) {a : AsSmall.{u + 1} J}
    (d d' : pointRing (piZero k) (𝟙 _) ((ι₀ ≫ h).app _ (nerveEquiv.symm a)))
    (hd : (edgeMap (piZero k) (cylinderLeg h hh.1 (nerveEquiv.symm a))).hom d =
      (edgeMap (piZero k) (cylinderLeg h hh.1 (nerveEquiv.symm a))).hom d') :
    ∃ (b : AsSmall.{u + 1} J) (f : a ⟶ b),
      (edgeMap (piZero k) ((nerve.edgeMk f).map (ι₀ ≫ h))).hom d =
        (edgeMap (piZero k) ((nerve.edgeMk f).map (ι₀ ≫ h))).hom d' := by
  have key := fun {p q : (animatedAlgebras k) _⦋0⦌} (e : SSet.Edge p q)
      (c c' : pointRing (piZero k) (𝟙 (animatedAlgebras k)) p) =>
    eq_iff_eq_of_heq
      (edgeMap_piZero_heq e c (cast (pointRing_piZero_carrier p) c) (cast_heq _ c).symm)
      (edgeMap_piZero_heq e c' (cast (pointRing_piZero_carrier p) c') (cast_heq _ c').symm)
  obtain ⟨b, f, hbf⟩ := exists_component_comp_eq_later hh (isColimitCocone_comp_lineSpace hh)
    (a := a) _ _ ((key (cylinderLeg h hh.1 (nerveEquiv.symm a)) d d').1 hd)
  exact ⟨b, f, (key ((nerve.edgeMk f).map (ι₀ ≫ h)) d d').2 hbf⟩

/-- An ideal at a stage that generates the unit ideal in the colimit does so at a later stage. -/
private theorem exists_stage_map_piZero_eq_top {J : Type u} [SmallCategory J] [IsFiltered J]
    {h : nerve (AsSmall.{u + 1} J) ⊗ Δ[1] ⟶ animatedAlgebras k}
    {x : (animatedAlgebras k) _⦋0⦌} (hh : InfinityCat.IsColimitCocone h x) {a : AsSmall.{u + 1} J}
    (I : Ideal (pointRing (piZero k) (𝟙 _) ((ι₀ ≫ h).app _ (nerveEquiv.symm a))))
    (hI : I.map (edgeMap (piZero k) (cylinderLeg h hh.1 (nerveEquiv.symm a))).hom.toRingHom = ⊤) :
    ∃ (b : AsSmall.{u + 1} J) (f : a ⟶ b),
      I.map (edgeMap (piZero k) ((nerve.edgeMk f).map (ι₀ ≫ h))).hom.toRingHom = ⊤ := by
  have := IsFiltered.of_equivalence (AsSmall.equiv.{u, u, u + 1} (C := J))
  exact exists_stage_ideal_map_hom_eq_top (C := AsSmall.{u + 1} J)
    (R := fun b => pointRing (piZero k) (𝟙 _) ((ι₀ ≫ h).app _ (nerveEquiv.symm b)))
    (S := pointRing (piZero k) (𝟙 _) x)
    (fun _ _ f => edgeMap (piZero k) ((nerve.edgeMk f).map (ι₀ ≫ h)))
    (fun b => edgeMap (piZero k) (cylinderLeg h hh.1 (nerveEquiv.symm b)))
    (fun _ _ _ f g => edgeMap_stage_comp h f g)
    (fun _ _ f => edgeMap_stage_comp_leg hh f)
    (fun c => by
      obtain ⟨v, d, hd⟩ := exists_stage_piZero hh c
      obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective v
      exact ⟨b, d, hd⟩)
    (fun _ d d' hd => exists_piZero_eq_later hh d d' hd) I hI

/-- An open set of the spectrum at a stage of a filtered colimit of algebras that contains the
image of the spectrum of the colimit contains that of a later stage. -/
private theorem exists_stage_seenPrimes_subset
    {J : Type u} [SmallCategory J] [IsFiltered J]
    {h : nerve (AsSmall.{u + 1} J) ⊗ Δ[1] ⟶ animatedAlgebras k}
    {x : (animatedAlgebras k) _⦋0⦌} (hh : InfinityCat.IsColimitCocone h x) {a : AsSmall.{u + 1} J}
    (U : TopologicalSpace.Opens
      (PrimeSpectrum (pointRing (piZero k) (𝟙 _) ((ι₀ ≫ h).app _ (nerveEquiv.symm a)))))
    (hU : seenPrimes (piZero k) (cylinderLeg h hh.1 (nerveEquiv.symm a)) ⊆ (U : Set _)) :
    ∃ (b : AsSmall.{u + 1} J) (f : a ⟶ b),
      seenPrimes (piZero k) ((nerve.edgeMk f).map (ι₀ ≫ h)) ⊆ (U : Set _) := by
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).1 U.isOpen.isClosed_compl
  have key : ∀ {R : Type u} [CommRing R]
      (φ : pointRing (piZero k) (𝟙 _) ((ι₀ ≫ h).app _ (nerveEquiv.symm a)) →+* R),
      Set.range (PrimeSpectrum.comap φ) ⊆ (U : Set _) ↔ I.map φ = ⊤ := fun φ => by
    rw [← PrimeSpectrum.zeroLocus_empty_iff_eq_top, Ideal.map, PrimeSpectrum.zeroLocus_span,
      ← PrimeSpectrum.preimage_comap_zeroLocus, ← hI, Set.range_subset_iff,
      Set.eq_empty_iff_forall_notMem]
    exact forall_congr' fun _ => not_not.symm
  obtain ⟨b, f, hf⟩ := exists_stage_map_piZero_eq_top hh I ((key _).1 hU)
  exact ⟨b, f, (key _).2 hf⟩

/-- Along a filtered colimit of algebras, a point of a Zariski open over the colimit lies in it
from a stage on. -/
theorem exists_stage_forall_mem (hP : IsZariskiOpen (animatedAlgebras.piZero k) D.proj P)
    {J : Type u} [SmallCategory J] [IsFiltered J]
    {h : nerve (AsSmall.{u + 1} J) ⊗ Δ[1] ⟶ animatedAlgebras k}
    {x : (animatedAlgebras k) _⦋0⦌} (hh : InfinityCat.IsColimitCocone h x) {a : AsSmall.{u + 1} J}
    {g y : D.points _⦋0⦌} (E : SSet.Edge g y) (hy : y ∈ P)
    (hE : D.proj.app _ E.edge = (cylinderLeg h hh.1
      (nerveEquiv.symm a : (nerve (AsSmall.{u + 1} J)) _⦋0⦌)).edge)
    (hs : D.proj.app _ g =
      (ι₀ ≫ h).app (op ⦋0⦌) (nerveEquiv.symm a : (nerve (AsSmall.{u + 1} J)) _⦋0⦌)) :
    ∃ (b : AsSmall.{u + 1} J) (f : a ⟶ b), ∀ (g' : D.points _⦋0⦌) (F : SSet.Edge g g'),
      D.proj.app _ F.edge = ((nerve.edgeMk f).map (ι₀ ≫ h)).edge → g' ∈ P := by
  obtain ⟨b, f, hbf⟩ := exists_stage_seenPrimes_subset hh _
    ((range_pointMap_subset_iff (piZero k) E _ hE hs
      (openAt (W := D.obj) hP g)).1 ((mem_iff_range_subset_openAt (W := D.obj) hP E).1 hy))
  exact ⟨b, f, fun g' F hF ↦ (mem_iff_range_subset_openAt (W := D.obj) hP F).2
    ((range_pointMap_subset_iff (piZero k) F _ hF hs _).2 hbf)⟩

/-- **Zariski open parts preserve filtered colimits of truncated algebras with the whole.** -/
theorem preservesFilteredColimitsOfTruncated_part {n : ℕ}
    (hD : PreservesFilteredColimitsOfTruncated n D)
    (hP : IsZariskiOpen (animatedAlgebras.piZero k) D.proj P) :
    PreservesFilteredColimitsOfTruncated n
      (⟨fullPart D.obj P, leftFibrations_fullPart D.property hfwd⟩ : Prestack k) := by
  intro J _ _ h x hh
  let K : SSet.{u + 1} := nerve (AsSmall.{u + 1} J)
  let h' : K ⊗ Δ[1] ⟶ animatedAlgebras k := h ≫ (truncated n).ι
  have hh' := isColimitCocone_comp_truncated_ι hh
  have := IsFiltered.of_equivalence (AsSmall.equiv.{u, u, u + 1} (C := J))
  refine (Ulift.isWeakEquivalence_iff_higherCat _).2
    ((isWeakEquivalence_fst_iff_pointsAtStart _ h' rfl).1 ?_)
  refine isWeakEquivalence_start_fullSubcomplex D.property hfwd hh'.1
    (fun A _ s => exists_homotopy_const_nerve_of_isFiltered A s)
    (isWeakEquivalence_fst_of_pointsAtStart D h' rfl
      ((Ulift.isWeakEquivalence_iff_higherCat _).1 (hD J h x hh))) fun c g y E hy _ hE ↦ ?_
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective c
  have hs : D.proj.app _ g = (ι₀ ≫ h').app (op ⦋0⦌) (nerveEquiv.symm a) :=
    (E.map D.proj).src_eq.symm.trans
      ((congrArg ((animatedAlgebras k).δ 1) hE).trans (InfinityCat.homotopyEdge h' _).src_eq)
  obtain ⟨b, f, hbf⟩ := exists_stage_forall_mem hP hh' E hy hE hs
  exact ⟨_, nerve.edgeMk f, hbf⟩

/-- **Zariski open parts of prestacks locally almost of finite type** are locally almost of finite
type. -/
theorem isLocallyAlmostOfFiniteType_part (hD : IsLocallyAlmostOfFiniteType D)
    (hP : IsZariskiOpen (animatedAlgebras.piZero k) D.proj P) :
    IsLocallyAlmostOfFiniteType
      (⟨fullPart D.obj P, leftFibrations_fullPart D.property hfwd⟩ : Prestack k) :=
  ⟨isConvergent_part hfwd hD.1 (isCoverDetected_of_isZariskiOpen hP),
    fun n ↦ preservesFilteredColimitsOfTruncated_part hfwd (hD.2 n) hP⟩

/-- **The part over an open covered part of a prestack locally almost of finite type** is locally
almost of finite type. -/
theorem isLocallyAlmostOfFiniteType_coveredPart {D W : Prestack k} (r : D.obj ⟶ W.obj)
    {ι : Type (u + 1)} (u : ι → W.points _⦋0⦌) (hD : IsLocallyAlmostOfFiniteType D)
    (hu : IsZariskiOpen (animatedAlgebras.piZero k) W.proj
      (coveredLocus (animatedAlgebras.piZero k) W.proj u)) :
    IsLocallyAlmostOfFiniteType (coveredPart r u) := by
  have h := IsZariskiOpen.preimage (animatedAlgebras.piZero k) hu r.left
  rw [Over.w r] at h
  exact isLocallyAlmostOfFiniteType_part (coveredPoints_forward r u) hD h

end LanglandsSpectral

end
