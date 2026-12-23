/-
The diagrams along a small perturbation for the hat complex are linked.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.MarkedLinks
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.Proofs.Perturbation

/-!
# Links along small perturbations

Along a small perturbation of the complex structure and the path of an embedded diagram for the hat
complex the discs into which a disc of the complex can break stay regular.  So the marked surfaces
at all times are linked, through the paths at the times between.

## Main definitions

* `FurtherProofs.ContactClass.readPaths V k K`: the paths that a diffeomorphism isotopic to `k`
  carries to `K`.

## Main results

* `FurtherProofs.ContactClass.hasRegularHatSolutions_markedPath`: regularity on marked surfaces.
* `FurtherProofs.ContactClass.markedLink_perturbed`: the links.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Function Filter Metric HeegaardFloer FloerAnalysis FloerAnalysis.SymFamily
  FurtherTheory.FloerNaturality
  FurtherProofs.FloerNaturality FloerTheory.BorderedUniqueness StatementNotions
open FloerAnalysis.AnalyticBridge (pointed data)

noncomputable section

namespace FurtherProofs.ContactClass

section Order

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ}
  {a b a' b' : Fin d → Set S} {π ρ : Equiv.Perm (Fin d)} {z : S}
  {G : Set (SymmetricProductSpace S d)} {x y : SymmetricProductSpace S d}

/-- Hat pieces do not depend on the order of the curves. -/
theorem isHatPiece_of_perm (ha : ∀ k, a' k = a (π k)) (hb : ∀ k, b' k = b (ρ k))
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsWhitneyDisk (torus a) (torus b) x y u) (hu' : IsWhitneyDisk (torus a') (torus b') x y u)
    (h : IsHatPiece a b z G (Quot.mk _ ⟨u, hu⟩ : WhitneyClass (torus a) (torus b) x y)) :
    IsHatPiece a' b' z G (Quot.mk _ ⟨u, hu'⟩ : WhitneyClass (torus a') (torus b') x y) := by
  obtain ⟨x₁, hx₁, y₁, hy₁, ψ, hμ, hz, hle⟩ := h
  obtain ⟨⟨v, hv⟩, rfl⟩ := Quot.exists_rep ψ
  have hv' : IsWhitneyDisk (torus a') (torus b') x₁ y₁ v := by
    rw [torus_eq_of_perm ha, torus_eq_of_perm hb]
    exact hv
  have ha' : ∀ k, a k = a' (π.symm k) := fun k => by rw [ha, π.apply_symm_apply]
  have hb' : ∀ k, b k = b' (ρ.symm k) := fun k => by rw [hb, ρ.apply_symm_apply]
  refine ⟨x₁, hx₁, y₁, hy₁, Quot.mk _ ⟨v, hv'⟩, hμ.imp (isMaslovIndex_of_perm ha hb hv hv')
    (isMaslovIndex_of_perm ha hb hv hv'), isClassMultiplicity_of_perm ha hb hv hv' hz,
    fun p hp m n hm hn => hle p (fun h => hp ?_) m n (isClassMultiplicity_of_perm ha' hb' hu' hu hm)
      (isClassMultiplicity_of_perm ha' hb' hv' hv hn)⟩
  rw [iUnion_union_distrib] at h ⊢
  rwa [funext ha, funext hb, π.surjective.iUnion_comp a, ρ.surjective.iUnion_comp b]

/-- Nor does the regularity of their discs. -/
theorem HasRegularHatSolutions.of_perm {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (h : HasRegularHatSolutions a b z G p J) (ha : ∀ k, a' k = a (π k)) (hb : ∀ k, b' k = b (ρ k)) :
    HasRegularHatSolutions a' b' z G p J := by
  rintro x hx y hy φ μ hμ1 hμ hφ u ⟨hac, hw, rfl, hol⟩ hne
  have hT := torus_eq_of_perm ha
  have hU := torus_eq_of_perm hb
  have hw' : IsWhitneyDisk (torus a) (torus b) x y u := by
    rw [← hT, ← hU]
    exact hw
  have ha' : ∀ k, a k = a' (π.symm k) := fun k => by rw [ha, π.apply_symm_apply]
  have hb' : ∀ k, b k = b' (ρ.symm k) := fun k => by rw [hb, ρ.apply_symm_apply]
  exact isRegularDisc_congr hT.symm hU.symm (h x hx y hy (Quot.mk _ ⟨u, hw'⟩) μ hμ1
    (isMaslovIndex_of_perm ha' hb' hw hw' hμ) (isHatPiece_of_perm ha' hb' hw hw' hφ) u
    ⟨hac, hw', rfl, hol⟩ hne)

end Order

/-- **Transversally cut out discs in hat pieces are regular.** -/
theorem hasRegularHatSolutions_of_hasRegularHatDiscs {D : PointedDiagram} {A : AnalyticData D}
    {S : Set D.Generator} {z : D.Surface} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} (hp : 2 < p)
    (hp' : p ≠ ⊤) (hJ : A.IsPath J)
    (h : HasRegularHatDiscs (range ∘ D.lower) (range ∘ D.upper) z (Subtype.val '' S) J) :
    HasRegularHatSolutions (range ∘ D.lower) (range ∘ D.upper) z (Subtype.val '' S) p J := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ φ μ hμ1 hμ hφ u hu _
  have hd := (TR.mem_moduliSpace_iff_isDisc (A := A) (J := ⟨J, hJ⟩)).1 hu
  refine isRegularDisc_of_stripRep A hp hp' ⟨J, hJ⟩ hd.1 ?_
  obtain ⟨r, hr⟩ := h x.1 (mem_image_of_mem _ hx) y.1 (mem_image_of_mem _ hy) φ μ hμ1 hμ hφ u hu
  obtain ⟨-, hw, rfl, -⟩ := hu
  exact ⟨r, hr⟩

variable {X : BasedThreeManifold} {s : X.SpinClass} {D : AnalyticDiagram X.orientation}
  {hd : 0 < D.genus + 1 - 1}

/-- A diagram that agrees with `D` up to the complex structure has the generators of `D`, read on
the marked surface. -/
theorem image_spinGenerators_markedSurface {E : AnalyticDiagram X.orientation}
    {h : D.Surface ≃ₜ E.Surface} {F : D.SymProduct → E.SymProduct} (hA : AgreeUpToStructure D E h F)
    (s : X.SpinClass) (y : SymmetricProductSpace E.Surface (E.genus + 1 - 1)) :
    y ∈ Subtype.val '' E.spinGenerators s ↔ ∃ x ∈ D.spinGenerators s, Carries h x.1 y := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨e, he⟩ := exists_equiv_spinGenerators s hA.1
    exact ⟨_, (e.symm ⟨y, hy⟩).2, (he _ ⟨y, hy⟩).2 (e.apply_symm_apply _).symm⟩
  · rintro ⟨x, hx, hxy⟩
    obtain ⟨y', hy'⟩ := exists_carries hA.1 x
    obtain rfl := Carries.unique hy' hxy
    exact ⟨y', mem_spinGenerators_of_carries hA.1 hy' hx, rfl⟩

/-- **The path on the marked surface is regular in hat pieces**, if the discs of the diagram that
agrees with `D` are cut out transversally. -/
theorem hasRegularHatSolutions_markedPath {E : AnalyticDiagram X.orientation}
    {h : D.Surface ≃ₜ E.Surface} {F : D.SymProduct → E.SymProduct} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 2 < p) (hp' : p ≠ ⊤) (hA : AgreeUpToStructure D E h F) {K : E.StructurePath}
    (hK : IsNearlySymmetricPathFor SymmetricProductSpace.mk E.nearDiagonal E.metric K)
    (hreg : HasRegularHatDiscs (range ∘ E.lower) (range ∘ E.upper) E.basepoint
      (Subtype.val '' E.spinGenerators s) K) :
    HasRegularHatSolutions (range ∘ (markedDiagram (pointed D hd) (markedSurface hA)).lower)
      (range ∘ (markedDiagram (pointed D hd) (markedSurface hA)).upper)
      ((markedSurface hA).map D.basepoint)
      (Subtype.val '' (markedGenerator (pointed D hd) (markedSurface hA) '' D.spinGenerators s)) p
      (markedPath hA K) := by
  obtain ⟨π, ρ, hπ, hρ⟩ := exists_equiv_circles hA.1
  have hbp : h D.basepoint = E.basepoint := hA.1.2.2.2.2.2.2
  have hmem := image_spinGenerators_markedSurface hA s
  have hE := hasRegularHatSolutions_of_hasRegularHatDiscs
    (D := pointed E (by rw [hA.1.1]; exact hd)) (A := data E _) (S := E.spinGenerators s) hp hp' hK
    hreg
  obtain ⟨g, lb, ub, S', inc, lo, up, bp, isD, sph, ma, nd, me, ex, mr, bm, dc⟩ := E
  obtain rfl : g = D.genus := hA.1.1
  have h1 := hE.of_perm (π := π.symm) (ρ := ρ.symm) (a' := range ∘ fun i => h ∘ D.lower i)
    (b' := range ∘ fun i => h ∘ D.upper i)
    (fun k => (congrArg (fun i => range (h ∘ D.lower i)) (π.apply_symm_apply k)).symm.trans
      (hπ (π.symm k)).symm)
    (fun k => (congrArg (fun i => range (h ∘ D.upper i)) (ρ.apply_symm_apply k)).symm.trans
      (hρ (ρ.symm k)).symm)
  have h2 : (Subtype.val '' (markedGenerator (pointed D hd) (markedSurface hA) ''
      D.spinGenerators s) : Set (SymmetricProductSpace S' (D.genus + 1 - 1))) = Subtype.val ''
        AnalyticDiagram.spinGenerators ⟨_, lb, ub, S', inc, lo, up, bp, isD, sph, ma, nd, me, ex,
          mr, bm, dc⟩ s := by
    ext y
    refine Iff.trans ⟨?_, ?_⟩ (hmem y).symm
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      obtain ⟨q, hq⟩ := SymmetricProductSpace.mk_surjective x.1
      exact ⟨x, hx, q, Equiv.refl _, hq, (symmetricMap_mk (markedSurface hA).map q).symm.trans
        (congrArg (symmetricMap (markedSurface hA).map) hq)⟩
    · rintro ⟨x, hx, hxy⟩
      exact ⟨_, ⟨x, hx, rfl⟩, map_eq_of_carries hxy⟩
  exact (congrArg₂ (fun z G => HasRegularHatSolutions (range ∘ fun i => h ∘ D.lower i)
    (range ∘ fun i => h ∘ D.upper i) z G p K) hbp h2).mpr h1

section Read

variable {S S' S'' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] [TopologicalSpace S'']
  [ChartedSpace ℂ S''] [RiemannSurface S''] [Nonempty S''] {d n : ℕ}
  {V : Set (SymmetricProductSpace S d)} {V' : Set (SymmetricProductSpace S' d)}

/-- The paths of endomorphisms that a diffeomorphism carries to the path `K`.  The diffeomorphism is
isotopic to the map `k` of surfaces relative to the points far from the diagonal. -/
def readPaths (V : Set (SymmetricProductSpace S d)) (k : S → S')
    (K : EndomorphismPath 𝓘(ℝ, Fin n → ℂ) (SymmetricProductSpace S' n)) :
    Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) :=
  {L | ∃ (Ψ : SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin n → ℂ)⟯
      SymmetricProductSpace S' n) (g : SymmetricProductSpace S d → SymmetricProductSpace S d),
    IsIsotopicRel (farTuples V) g ∧ (∀ x, Carries k (g x) (Ψ x)) ∧ ∀ r x v,
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin n → ℂ) Ψ x (L r x v) =
        K r (Ψ x) (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin n → ℂ) Ψ x v)}

/-- The identity carries a path to itself. -/
theorem mem_readPaths {k : S → S} (hk : ∀ x, k x = x)
    (K : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) : K ∈ readPaths V k K := by
  refine ⟨Diffeomorph.refl _ _ _, id, isIsotopicRel_id, fun x => ?_, fun r x v => ?_⟩
  · obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
    exact ⟨p, Equiv.refl _, rfl, congrArg SymmetricProductSpace.mk (funext fun i => hk (p i))⟩
  · show mfderiv _ _ id x (K r x v) = K r x (mfderiv _ _ id x v)
    rw [mfderiv_id]
    rfl

/-- Diffeomorphisms that are isotopic to a map of surfaces keep these sets. -/
theorem carriedPath_mem_readPaths {k : S' → S''} {σ : S → S'}
    {H : SymmetricProductSpace S d ≃ₜ SymmetricProductSpace S' d} (hH : ∀ x, Carries σ x (H x))
    (hV : MapsTo H (farTuples V) (farTuples V'))
    {Φ : SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
      SymmetricProductSpace S' d} (hΦ : IsIsotopicRel (farTuples V) (H.symm ∘ Φ))
    {K : EndomorphismPath 𝓘(ℝ, Fin n → ℂ) (SymmetricProductSpace S'' n)}
    {L : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d)}
    (hL : L ∈ readPaths V' k K) : carriedPath Φ.symm L ∈ readPaths V (k ∘ σ) K := by
  obtain ⟨Ψ, g, hg, hk, hi⟩ := hL
  refine ⟨Φ.trans Ψ, H.symm ∘ g ∘ Φ, ?_, fun x => ?_, fun r x v => ?_⟩
  · refine (congrArg (IsIsotopicRel _) (funext fun x => ?_)).mp ((hg.conj H hV).comp hΦ)
    exact congrArg (fun z => H.symm (g z)) (H.apply_symm_apply (Φ x))
  · obtain ⟨p, τ, hp, hτ⟩ := hk (Φ x)
    obtain ⟨q, ρ, hq, hρ⟩ := hH (H.symm (g (Φ x)))
    rw [H.apply_symm_apply, ← hp] at hρ
    obtain ⟨π, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 hρ
    exact ⟨q, τ.trans (π.trans ρ), hq, hτ⟩
  · have hd : ∀ w, mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin n → ℂ) (Φ.trans Ψ) x w =
        mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin n → ℂ) Ψ (Φ x)
          (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Φ x w) := fun w => DFunLike.congr_fun
      (mfderiv_comp x (Ψ.mdifferentiable (by simp) _) (Φ.mdifferentiable (by simp) x)) w
    exact (hd _).trans ((congrArg _ ((intertwines_carriedPath Φ.symm L).symm r x v)).trans
      ((hi r (Φ x) _).trans (congrArg _ (hd v).symm)))

end Read

section Family

variable {E : ℝ → AnalyticDiagram X.orientation} {h : ∀ t, D.Surface ≃ₜ (E t).Surface}
  {F : ∀ t, D.SymProduct → (E t).SymProduct}

/-- The paths on a marked surface that are read from the record `E r` of a family of records of one
diagram, at the times `0 ≤ r ≤ 1`. -/
def readings (hd : 0 < D.genus + 1 - 1) (h : ∀ t, D.Surface ≃ₜ (E t).Surface)
    (K : ∀ t, (E t).StructurePath) (X : MarkedSurface D.Surface) (r : ℝ) :
    Set (EndomorphismPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
      (SymmetricProductSpace X.Carrier (D.genus + 1 - 1))) :=
  {L | r ∈ Icc (0 : ℝ) 1 ∧
    L ∈ readPaths (markedData X (data D hd)).nearDiagonal (h r ∘ X.map.symm) (K r)}

/-- These sets are kept by the diffeomorphisms between marked surfaces. -/
theorem areKept_readings (K : ∀ t, (E t).StructurePath) :
    AreKept (data D hd) (readings hd h K) := fun X X' Φ hΦ r L hL => by
  have h1 := carriedPath_mem_readPaths (σ := X.map.symm.trans X'.map) (fun x => by
    obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
    exact ⟨p, Equiv.refl _, rfl, (symmetricMap_mk (X.map.symm.trans X'.map) p).symm⟩)
    (mapsTo_farTuples_marked X X') hΦ hL.2
  rw [show (h r ∘ X'.map.symm) ∘ (X.map.symm.trans X'.map) = h r ∘ X.map.symm from
    funext fun x => congrArg (h r) (X'.map.symm_apply_apply _)] at h1
  exact ⟨hL.1, h1⟩

/-- The path of a record is read on the marked surface of the record. -/
theorem markedPath_mem_readPaths {E : AnalyticDiagram X.orientation} {h : D.Surface ≃ₜ E.Surface}
    {F : D.SymProduct → E.SymProduct} (hA : AgreeUpToStructure D E h F) (K : E.StructurePath)
    (V : Set (SymmetricProductSpace (markedSurface hA).Carrier (D.genus + 1 - 1))) :
    markedPath hA K ∈ readPaths V (h ∘ (markedSurface hA).map.symm) K := by
  obtain ⟨g, lb, ub, S', inc, lo, up, bp, isD, sph, ma, nd, me, ex, mr, bm, dc⟩ := E
  obtain rfl : g = D.genus := hA.1.1
  exact mem_readPaths (fun x => h.apply_symm_apply x) K

/-- **The marked surfaces at all times are linked** along a smooth family on a weakly admissible
diagram, through the paths at the times between, if the discs into which a disc of the hat complex
can break are cut out transversally. -/
theorem markedLink_perturbed (hadm : D.IsAdmissibleFor Flavour.hat s)
    (hA : ∀ t ∈ Icc (0 : ℝ) 1, AgreeUpToStructure D (E t) (h t) (F t))
    (K : ∀ t, (E t).StructurePath)
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, IsNearlySymmetricPathFor SymmetricProductSpace.mk
      (E t).nearDiagonal (E t).metric (K t))
    (hs : DependsSmoothly (E := ℂ) (E' := fun _ => ℂ) (Y := fun t => (E t).Surface) (fun t => h t)
      (fun _ _ => Complex.I • ContinuousLinearMap.id ℝ ℂ) (Icc (0 : ℝ) 1) univ)
    (hsK : DependsSmoothly (E := Fin (D.genus + 1 - 1) → ℂ)
      (E' := fun p : ℝ × ℝ => Fin ((E p.1).genus + 1 - 1) → ℂ)
      (Y := fun p => (E p.1).SymProduct) (fun p => F p.1) (fun p => K p.1 p.2)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (repeatedTuples D.Surface (D.genus + 1 - 1))ᶜ)
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, HasRegularHatDiscs (range ∘ (E t).lower) (range ∘ (E t).upper)
      (E t).basepoint (Subtype.val '' (E t).spinGenerators s) (K t)) (t t' : ℝ) :
    MarkedLink (data D hd) (D.spinGenerators s) (0 : Fin 1) (readings hd h K)
      (perturbedSurface hA t) (perturbedSurface hA t') (perturbedPath hA K t)
      (perturbedPath hA K t') (Real.smoothTransition t) (Real.smoothTransition t') := by
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have hP := areKept_readings (hd := hd) (h := h) K
  let R : ℝ → ℝ → Prop := fun t t' => MarkedLink (data D hd) (D.spinGenerators s) (0 : Fin 1)
    (readings hd h K) (perturbedSurface hA t) (perturbedSurface hA t') (perturbedPath hA K t)
    (perturbedPath hA K t') (Real.smoothTransition t) (Real.smoothTransition t')
  refine PreconnectedSpace.induction₂' R (fun t₀ => ?_)
    ⟨fun _ _ _ (h1 : MarkedLink ..) h2 => h1.trans h2 hP⟩ t t'
  have hloc : ∀ᶠ t in 𝓝 (0 : ℝ), R (t₀ + 0) (t₀ + t) :=
    eventually_markedLink (A := data D hd) (isSurfaceFamily_perturbed hA hs t₀)
      (dependsSmoothly_perturbedPath hA K hsK t₀)
      (fun t => isPath_markedPath hd _ (hK _ (smoothTransition_mem _))) hP
      (contDiff_perturbedTime t₀)
      (fun t => ⟨smoothTransition_mem _, markedPath_mem_readPaths _ _ _⟩) rfl (0 : Fin 1)
      (fun x hx y hxy => (SpinClass.mem_spinGenerators_iff_joined' D hx).2 hxy)
      (FloerTheory.GenericPaths.hasDomainAntichain_of_isAdmissibleFor hd hadm)
      (hasRegularHatSolutions_markedPath (by norm_num) ENNReal.ofNat_ne_top _
        (hK _ (smoothTransition_mem _)) (hreg _ (smoothTransition_mem _)))
  have h2 : Tendsto (fun t : ℝ => t - t₀) (𝓝 t₀) (𝓝 0) := by
    simpa using (continuous_sub_right t₀).tendsto t₀
  filter_upwards [h2.eventually hloc] with t ht
  rw [add_zero, add_sub_cancel] at ht
  exact ⟨ht, MarkedLink.symm ht hP⟩

end Family

end FurtherProofs.ContactClass

end
