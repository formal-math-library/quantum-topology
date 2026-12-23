/-
The linking of a knot of a Heegaard surface of genus two with its push-off.
-/
import Canon.Lemmas.FloerLinks.Greene.Recognition.LinkingCircle
import Canon.Lemmas.Knot.ComplementCircleMap
import Canon.Lemmas.Manifold3.HandlebodyTwoGenerators

/-!
# The surface framing

On a handlebody of genus two the winding of a circle map on a loop is the combination of its
windings on two loops dual to two circle maps.  A knot pushed into the other handlebody misses
the first one, so its linking with the knot is the combination of the linkings of the knot with
two circles inside the first handlebody.

## Main results

* `FloerLinks.Greene.exists_linkingMap`: a circle map which winds once on the meridian of
  every positive tube.
* `FloerLinks.Greene.hasWinding_of_dual`: the combination on a handlebody.
* `FloerLinks.Greene.hasLinking_of_mem_fst`: the linking with a knot inside the first
  handlebody.
* `FloerLinks.Greene.hasLinking_pushOff`: the surface framing from the linking with two
  circles.
-/

open Metric Set Manifold3
open scoped Manifold ContDiff Real unitInterval

noncomputable section

namespace FloerLinks.Greene

open Knot.SphereTunnel (S3)

/-- The complement of a knot has a circle map which winds once on the meridian of every positive
tube. -/
theorem exists_linkingMap (j : Knot.Link (𝓡 3) S3 1) :
    ∃ Θ : C(j.complement, Circle), ∀ U : Knot.Tube j,
      U.PreservesOrientation (Manifold.sphereOrientation 3) → ∀ μ : ℝ → j.complement,
        (∀ t, (μ t : S3) = U 0 (0, Complex.exp ((t : ℂ) * Complex.I))) →
          HasWinding (fun t => Θ (μ t)) 1 := by
  obtain ⟨Θ, -, hΘ⟩ := j.exists_circle_map_complement
  refine ⟨Θ, fun U hU μ hμ => ?_⟩
  have h := hΘ (U.basePoint 0)
    (FundamentalGroup.fundamentalGroupMulEquivOfPath (Path.refl _) (U.meridianClass 0))
    ⟨U, hU, Path.refl _, rfl⟩
  rw [FundamentalGroup.map_fundamentalGroupMulEquivOfPath,
    Circle.fundamentalGroupEquiv_mulEquivOfPath] at h
  have hc : Continuous μ := by
    refine continuous_induced_rng.2 ?_
    rw [show ((↑) : j.complement → S3) ∘ μ =
      fun t : ℝ => U 0 (0, Complex.exp ((t : ℂ) * Complex.I)) from funext hμ]
    exact (U.contMDiff 0).continuous.comp (by fun_prop)
  refine (hasWinding_iff_fundamentalGroupEquiv (Θ.continuous.comp hc)
    ((U.torusLoop 0 1 0).map Θ.continuous) (fun s => congrArg Θ (Subtype.ext ?_)) 1).2 h
  rw [hμ]
  show U 0 (((0 : ℤ) : ℝ) * (2 * π * s), _) = U 0 (0, _)
  push_cast
  congr 3 <;> ring

/-- A closed curve gives a class at every base point whose value is its winding. -/
theorem exists_class {X : Type*} [TopologicalSpace X] [PathConnectedSpace X] (c : C(ℝ, X))
    (hc : c (2 * π) = c 0) (x : X) : ∃ g : FundamentalGroup X x, ∀ (φ : C(X, Circle)) (d : ℤ),
      HasWinding (fun t => φ (c t)) d ↔ windingHom φ x g = Multiplicative.ofAdd d := by
  let p : Path (c 0) (c 0) :=
    { toFun := fun s => c (2 * π * s)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp [hc] }
  refine ⟨FundamentalGroup.fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath (c 0) x)
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)), fun φ d => ?_⟩
  rw [windingHom_mulEquivOfPath]
  exact hasWinding_iff_fundamentalGroupEquiv (φ.continuous.comp c.continuous)
    (p.map φ.continuous) (fun _ => rfl) d

/-- **On a handlebody of genus two the winding on a loop is the combination of the windings on
two dual loops.** -/
theorem hasWinding_of_dual {H : Set S3} (hH : IsSmoothHandlebody 2 H) (φ : Fin 2 → C(H, Circle))
    (c : Fin 2 → C(ℝ, H)) (hc : ∀ i, c i (2 * π) = c i 0)
    (hdual : ∀ i l, HasWinding (fun t => φ i (c l t)) (if i = l then 1 else 0))
    (κ : C(ℝ, H)) (hκ : κ (2 * π) = κ 0) {n : Fin 2 → ℤ}
    (hn : ∀ i, HasWinding (fun t => φ i (κ t)) (n i)) (Θ : C(H, Circle)) {a : Fin 2 → ℤ}
    (ha : ∀ i, HasWinding (fun t => Θ (c i t)) (a i)) :
    HasWinding (fun t => Θ (κ t)) (n 0 * a 0 + n 1 * a 1) := by
  have hpc : PathConnectedSpace H := by
    obtain ⟨f, hf, -, rfl⟩ := hH
    exact isPathConnected_iff_pathConnectedSpace.1
      ((isPathConnected_smoothHandlebody 2).image' hf.contMDiffOn.continuousOn)
  obtain ⟨e, he⟩ := exists_surjective_freeGroup_two hH (κ 0)
  let E : Fin 2 → FreeGroup (Fin 2) →* Multiplicative ℤ := fun i =>
    FreeGroup.lift fun l => Multiplicative.ofAdd (if l = i then (1 : ℤ) else 0)
  have key : ∀ (ψ : C(H, Circle)) (w : FreeGroup (Fin 2)),
      (windingHom ψ (κ 0) (e w)).toAdd =
        (windingHom ψ (κ 0) (e (FreeGroup.of 0))).toAdd * (E 0 w).toAdd +
          (windingHom ψ (κ 0) (e (FreeGroup.of 1))).toAdd * (E 1 w).toAdd := by
    intro ψ w
    induction w using FreeGroup.induction_on with
    | C1 => simp only [map_one, toAdd_one]; ring
    | of i => fin_cases i <;> simp [E]
    | inv_of i ih => simp only [map_inv, toAdd_inv, ih]; ring
    | mul x y hx hy => simp only [map_mul, toAdd_mul, hx, hy]; ring
  have cls : ∀ γ : C(ℝ, H), γ (2 * π) = γ 0 → ∃ u : Fin 2 → ℤ, ∀ (ψ : C(H, Circle)) (d : ℤ),
      HasWinding (fun t => ψ (γ t)) d →
        d = (windingHom ψ (κ 0) (e (FreeGroup.of 0))).toAdd * u 0 +
          (windingHom ψ (κ 0) (e (FreeGroup.of 1))).toAdd * u 1 := by
    intro γ hγ
    obtain ⟨g, hg⟩ := exists_class γ hγ (κ 0)
    obtain ⟨w, rfl⟩ := he g
    refine ⟨fun i => (E i w).toAdd, fun ψ d hd => ?_⟩
    rw [← key ψ w, (hg ψ d).1 hd]
    rfl
  choose C hC using fun l => cls (c l) (hc l)
  obtain ⟨u, hu⟩ := cls κ hκ
  obtain ⟨N, hN⟩ := exists_hasWinding (f := fun t => Θ (κ t))
    (Θ.continuous.comp κ.continuous) (congrArg Θ hκ)
  set M : Fin 2 → Fin 2 → ℤ :=
    fun i l => (windingHom (φ i) (κ 0) (e (FreeGroup.of l))).toAdd with hM
  set T : Fin 2 → ℤ := fun l => (windingHom Θ (κ 0) (e (FreeGroup.of l))).toAdd with hT
  have d00 : 1 = M 0 0 * C 0 0 + M 0 1 * C 0 1 := by simpa using hC 0 _ _ (hdual 0 0)
  have d01 : 0 = M 0 0 * C 1 0 + M 0 1 * C 1 1 := by simpa using hC 1 _ _ (hdual 0 1)
  have d10 : 0 = M 1 0 * C 0 0 + M 1 1 * C 0 1 := by simpa using hC 0 _ _ (hdual 1 0)
  have d11 : 1 = M 1 0 * C 1 0 + M 1 1 * C 1 1 := by simpa using hC 1 _ _ (hdual 1 1)
  have n0 : n 0 = M 0 0 * u 0 + M 0 1 * u 1 := hu _ _ (hn 0)
  have n1 : n 1 = M 1 0 * u 0 + M 1 1 * u 1 := hu _ _ (hn 1)
  have a0 : a 0 = T 0 * C 0 0 + T 1 * C 0 1 := hC 0 _ _ (ha 0)
  have a1 : a 1 = T 0 * C 1 0 + T 1 * C 1 1 := hC 1 _ _ (ha 1)
  have hN' : N = T 0 * u 0 + T 1 * u 1 := hu _ _ hN
  have hdet : (M 0 0 * M 1 1 - M 0 1 * M 1 0) * (C 0 0 * C 1 1 - C 1 0 * C 0 1) = 1 := by
    linear_combination (-M 1 0 * C 1 0 - M 1 1 * C 1 1) * d00 +
      (M 1 0 * C 0 0 + M 1 1 * C 0 1) * d01 - d11
  have hD : M 0 0 * M 1 1 - M 0 1 * M 1 0 ≠ 0 := fun h => by simp [h] at hdet
  have hX : u 0 - C 0 0 * n 0 - C 1 0 * n 1 = 0 := by
    refine (mul_eq_zero.1 (?_ : (M 0 0 * M 1 1 - M 0 1 * M 1 0) *
      (u 0 - C 0 0 * n 0 - C 1 0 * n 1) = 0)).resolve_left hD
    linear_combination M 1 1 * (n 0 * d00 + n 1 * d01 - n0) -
      M 0 1 * (n 0 * d10 + n 1 * d11 - n1)
  have hY : u 1 - C 0 1 * n 0 - C 1 1 * n 1 = 0 := by
    refine (mul_eq_zero.1 (?_ : (M 0 0 * M 1 1 - M 0 1 * M 1 0) *
      (u 1 - C 0 1 * n 0 - C 1 1 * n 1) = 0)).resolve_left hD
    linear_combination M 0 0 * (n 0 * d10 + n 1 * d11 - n1) -
      M 1 0 * (n 0 * d00 + n 1 * d01 - n0)
  have : N = n 0 * a 0 + n 1 * a 1 := by
    rw [hN', a0, a1]
    linear_combination T 0 * hX + T 1 * hY
  exact this ▸ hN

/-- **The linking with a knot inside the first handlebody** is the combination of the linkings
with two dual circles inside it by its windings. -/
theorem hasLinking_of_mem_fst {H₁ H₂ : Set S3} (hs : IsSmoothHeegaardSplitting 2 H₁ H₂)
    {k : Knot.Link (𝓡 3) S3 1} (hk : ∀ t, k 0 t ≠ Knot.spherePole) {U : Knot.Tube k}
    (hU : U.PreservesOrientation (Manifold.sphereOrientation 3))
    (hUs : IsSurfaceTube H₁ H₂ U) (φ : Fin 2 → C(H₁, Circle))
    (c : Fin 2 → Knot.Link (𝓡 3) S3 1) (hc₁ : ∀ i t, c i 0 t ∈ H₁) (hc₂ : ∀ i t, c i 0 t ∉ H₂)
    (hcp : ∀ i t, c i 0 t ≠ Knot.spherePole)
    (hdual : ∀ i l, HasWinding (fun t => φ i ⟨c l 0 t, hc₁ l t⟩) (if i = l then 1 else 0))
    {b : Fin 2 → ℤ} (hb : ∀ i, HasLinking k (c i 0) (b i))
    (e : Knot.Link (𝓡 3) S3 1) (he₁ : ∀ t, e 0 t ∈ H₁) (he₂ : ∀ t, e 0 t ∉ H₂)
    (hep : ∀ t, e 0 t ≠ Knot.spherePole) {n : Fin 2 → ℤ}
    (hn : ∀ i, HasWinding (fun t => φ i ⟨e 0 t, he₁ t⟩) (n i)) :
    HasLinking k (e 0) (n 0 * b 0 + n 1 * b 1) := by
  -- a push-off into the second handlebody which misses the pole
  obtain ⟨r, hr, hrp⟩ : ∃ r : ℝ, 0 < r ∧ ∀ t, U 0 (t, r * Complex.I) ≠ Knot.spherePole := by
    by_cases h : ∀ t, U 0 (t, ((1 : ℝ) : ℂ) * Complex.I) ≠ Knot.spherePole
    · exact ⟨1, one_pos, h⟩
    push Not at h
    obtain ⟨t₀, h₀⟩ := h
    refine ⟨1 / 2, by norm_num, fun t ht => ?_⟩
    have := congrArg Complex.im (U.injective (ht.trans h₀.symm)).2.1
    norm_num at this
  let j : Knot.Link (𝓡 3) S3 1 :=
    { toFun := fun _ t => U 0 (t, r * Complex.I)
      contMDiff' := fun _ => Knot.Tube.contMDiff_comp_curve (U.contMDiff 0) contDiff_id
        contDiff_const
      periodic' := fun _ t => U.periodic 0 t _
      mfderiv_ne_zero' := fun _ t => Knot.Tube.mfderiv_comp_ne_zero (U.contMDiff 0)
        (hasDerivAt_id t) (hasDerivAt_const t _) (Or.inl one_ne_zero) (U.mfderiv_injective 0 _)
      injective' := fun _ _ _ _ h =>
        ⟨Subsingleton.elim _ _, U.exists_int_of_apply_eq h⟩ }
  have hjH : ∀ y ∈ H₁, y ∉ j.carrier := fun y hy h => by
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 h
    have := ((hUs t _).1.1 hy)
    simp at this
    linarith
  have hkc : ∀ d : Knot.Link (𝓡 3) S3 1, (∀ t, d 0 t ∉ H₂) →
      ∀ t, d 0 t ∉ k.carrier ∧ k 0 t ∉ d.carrier := fun d hd t => by
    refine ⟨fun h => ?_, fun h => ?_⟩ <;> obtain ⟨l, s, hs'⟩ := mem_iUnion.1 h <;>
      rw [Subsingleton.elim l 0] at hs'
    · rw [← U.core] at hs'
      exact hd t (hs' ▸ (hUs s 0).2.2 (by simp))
    · exact hd s (by rw [hs', ← U.core]; exact (hUs t 0).2.2 (by simp))
  -- outside the second handlebody the knot and the push-off link alike
  have move : ∀ d : Knot.Link (𝓡 3) S3 1, (∀ t, d 0 t ∉ H₂) → ∀ N : ℤ,
      HasLinking d (k 0) N ↔ HasLinking d (j 0) N := by
    intro d hd N
    have key : ∀ g : I → I, Continuous g → HasLinking d (fun t => U 0 (t, ((g 0 : ℝ) * r : ℝ) *
        Complex.I)) N → HasLinking d (fun t => U 0 (t, ((g 1 : ℝ) * r : ℝ) * Complex.I)) N := by
      intro g hg h
      have hcont : Continuous fun p : I × ℝ =>
          U 0 (p.2, (((g p.1 : ℝ) * r : ℝ) : ℂ) * Complex.I) :=
        (U.contMDiff 0).continuous.comp (by fun_prop)
      refine HasLinking.of_homotopy (k := d) ⟨_, hcont⟩ (fun s => ?_) (fun p h' => ?_) h
      · show U 0 (2 * π, _) = U 0 (0, _)
        simpa using U.periodic 0 0 ((((g s : ℝ) * r : ℝ) : ℂ) * Complex.I)
      · obtain ⟨l, s, hs'⟩ := mem_iUnion.1 h'
        rw [Subsingleton.elim l 0] at hs'
        refine hd s (hs' ▸ (hUs _ _).2.2 ?_)
        simp
        exact mul_nonneg (g p.1).2.1 hr.le
    have e0 : (fun t => U 0 (t, (((0 : I) : ℝ) * r : ℝ) * Complex.I)) = k 0 :=
      funext fun t => by simp [U.core]
    have e1 : (fun t => U 0 (t, (((1 : I) : ℝ) * r : ℝ) * Complex.I)) = j 0 :=
      funext fun t => by simp [j]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · exact e1 ▸ key id continuous_id (e0.symm ▸ h)
    · have h' := key unitInterval.symm unitInterval.continuous_symm
      rw [unitInterval.symm_zero, unitInterval.symm_one, e1, e0] at h'
      exact h' h
  obtain ⟨Θk, hΘk⟩ := exists_linkingMap k
  obtain ⟨Θj, hΘj⟩ := exists_linkingMap j
  obtain ⟨V, -, hV, -⟩ :=
    Knot.Tube.exists_isZeroFramed_preservesOrientation_sphere j isOpen_univ (subset_univ _)
  have hjd : ∀ d : Knot.Link (𝓡 3) S3 1, (∀ t, d 0 t ∈ H₁) → ∀ t, j 0 t ∉ d.carrier :=
    fun d hd t h => by
      obtain ⟨l, s, hs'⟩ := mem_iUnion.1 h
      rw [Subsingleton.elim l 0] at hs'
      exact hjH _ (hd s) (hs' ▸ mem_iUnion.2 ⟨0, t, rfl⟩)
  -- the windings of the map of the push-off on the two circles
  have hjc : ∀ i, HasWinding (fun t => Θj ⟨c i 0 t, hjH _ (hc₁ i t)⟩) (b i) := by
    intro i
    have h1 : HasLinking (c i) (k 0) (b i) :=
      hasLinking_of_hasWinding (hcp i) hk (fun t => (hkc _ (hc₂ i) t).1) hU (hΘk U hU)
        (hb i U hU Θk (hΘk U hU) (fun t => ⟨c i 0 t, (hkc _ (hc₂ i) t).1⟩) fun _ => rfl)
    have h3 := (move _ (hc₂ i) _).1 h1
    obtain ⟨Θc, hΘc⟩ := exists_linkingMap (c i)
    obtain ⟨W, -, hW, -⟩ := Knot.Tube.exists_isZeroFramed_preservesOrientation_sphere (c i)
      isOpen_univ (subset_univ _)
    exact hasLinking_of_hasWinding hrp (hcp i) (hjd _ (hc₁ i)) hW (hΘc W hW)
      (h3 W hW Θc (hΘc W hW) (fun t => ⟨j 0 t, hjd _ (hc₁ i) t⟩) fun _ => rfl) V hV Θj (hΘj V hV)
      (fun t => ⟨c i 0 t, hjH _ (hc₁ i t)⟩) fun _ => rfl
  -- on the first handlebody
  let Θ : C(H₁, Circle) := Θj.comp ⟨fun y => ⟨y, hjH y y.2⟩, by fun_prop⟩
  let cc : Fin 2 → C(ℝ, H₁) := fun i =>
    ⟨fun t => ⟨c i 0 t, hc₁ i t⟩, ((c i).contMDiff 0).continuous.subtype_mk _⟩
  let κ : C(ℝ, H₁) := ⟨fun t => ⟨e 0 t, he₁ t⟩, (e.contMDiff 0).continuous.subtype_mk _⟩
  have hN : HasWinding (fun t => Θj ⟨e 0 t, hjH _ (he₁ t)⟩) (n 0 * b 0 + n 1 * b 1) :=
    hasWinding_of_dual hs.isSmoothHandlebody_fst φ cc
      (fun i => Subtype.ext (by simpa [cc] using (c i).periodic 0 0)) hdual κ
      (Subtype.ext (by simpa [κ] using e.periodic 0 0)) hn Θ hjc
  have h4 := (move e he₂ _).2 (hasLinking_of_hasWinding hep hrp (fun t => hjH _ (he₁ t)) hV
    (hΘj V hV) hN)
  obtain ⟨Θe, hΘe⟩ := exists_linkingMap e
  obtain ⟨W, -, hW, -⟩ := Knot.Tube.exists_isZeroFramed_preservesOrientation_sphere e
    isOpen_univ (subset_univ _)
  exact hasLinking_of_hasWinding hk hep (fun t => (hkc e he₂ t).2) hW (hΘe W hW)
    (h4 W hW Θe (hΘe W hW) (fun t => ⟨k 0 t, (hkc e he₂ t).2⟩) fun _ => rfl)

/-- **The surface framing**: the push-off into the first handlebody links the knot by the
combination of the linkings of the knot with two circles inside that handlebody. -/
theorem hasLinking_pushOff {H₁ H₂ : Set S3} (hs : IsSmoothHeegaardSplitting 2 H₁ H₂)
    {k : Knot.Link (𝓡 3) S3 1} (hk : ∀ t, k 0 t ≠ Knot.spherePole) {U : Knot.Tube k}
    (hU : U.PreservesOrientation (Manifold.sphereOrientation 3))
    (hUs : IsSurfaceTube H₁ H₂ U) (φ : Fin 2 → C(H₁, Circle))
    (c : Fin 2 → Knot.Link (𝓡 3) S3 1) (hc₁ : ∀ i t, c i 0 t ∈ H₁) (hc₂ : ∀ i t, c i 0 t ∉ H₂)
    (hcp : ∀ i t, c i 0 t ≠ Knot.spherePole)
    (hdual : ∀ i l, HasWinding (fun t => φ i ⟨c l 0 t, hc₁ l t⟩) (if i = l then 1 else 0))
    {n : Fin 2 → ℤ} (hkH : ∀ t, k 0 t ∈ H₁)
    (hn : ∀ i, HasWinding (fun t => φ i ⟨k 0 t, hkH t⟩) (n i))
    {b : Fin 2 → ℤ} (hb : ∀ i, HasLinking k (c i 0) (b i)) :
    HasLinking k (fun t => U 0 (t, -Complex.I)) (n 0 * b 0 + n 1 * b 1) := by
  -- a push-off into the first handlebody which misses the pole
  obtain ⟨r, hr, hrp⟩ : ∃ r : ℝ, 0 < r ∧ ∀ t, U 0 (t, -(r * Complex.I)) ≠ Knot.spherePole := by
    by_cases h : ∀ t, U 0 (t, -(((1 : ℝ) : ℂ) * Complex.I)) ≠ Knot.spherePole
    · exact ⟨1, one_pos, h⟩
    push Not at h
    obtain ⟨t₀, h₀⟩ := h
    refine ⟨1 / 2, by norm_num, fun t ht => ?_⟩
    have := congrArg Complex.im (U.injective (ht.trans h₀.symm)).2.1
    norm_num at this
  let e : Knot.Link (𝓡 3) S3 1 :=
    { toFun := fun _ t => U 0 (t, -(r * Complex.I))
      contMDiff' := fun _ => Knot.Tube.contMDiff_comp_curve (U.contMDiff 0) contDiff_id
        contDiff_const
      periodic' := fun _ t => U.periodic 0 t _
      mfderiv_ne_zero' := fun _ t => Knot.Tube.mfderiv_comp_ne_zero (U.contMDiff 0)
        (hasDerivAt_id t) (hasDerivAt_const t _) (Or.inl one_ne_zero) (U.mfderiv_injective 0 _)
      injective' := fun _ _ _ _ h =>
        ⟨Subsingleton.elim _ _, U.exists_int_of_apply_eq h⟩ }
  have hmem : ∀ (s : I) t, U 0 (t, -(((s : ℝ) * r : ℝ) : ℂ) * Complex.I) ∈ H₁ := fun s t =>
    (hUs t _).1.2 (by simpa using mul_nonneg s.2.1 hr.le)
  have he₁ : ∀ t, e 0 t ∈ H₁ := fun t => (hUs t _).1.2 (by simp; exact hr.le)
  have he₂ : ∀ t, e 0 t ∉ H₂ := fun t h => by
    have := (hUs t _).2.1 h
    simp at this
    linarith
  have hne : ∀ i, HasWinding (fun t => φ i ⟨e 0 t, he₁ t⟩) (n i) := by
    intro i
    have hcont : Continuous fun p : I × ℝ =>
        φ i ⟨U 0 (p.2, -(((p.1 : ℝ) * r : ℝ) : ℂ) * Complex.I), hmem p.1 p.2⟩ :=
      (φ i).continuous.comp (((U.contMDiff 0).continuous.comp (by fun_prop)).subtype_mk _)
    have h := HasWinding.of_homotopy ⟨_, hcont⟩
      (fun s => congrArg (φ i) (Subtype.ext (by
        simpa using U.periodic 0 0 (-(((s : ℝ) * r : ℝ) : ℂ) * Complex.I)))) (d := n i) (by
          simpa [U.core] using hn i)
    simpa [e, neg_mul] using h
  have h4 : HasLinking k (e 0) (n 0 * b 0 + n 1 * b 1) :=
    hasLinking_of_mem_fst hs hk hU hUs φ c hc₁ hc₂ hcp hdual hb e he₁ he₂ hrp hne
  -- stretch the push-off
  let z : I → ℂ := fun s => -((((1 - s : ℝ) * r + s : ℝ) : ℂ) * Complex.I)
  have hz : ∀ s : I, z s ≠ 0 := fun s => neg_ne_zero.2 (mul_ne_zero
    (Complex.ofReal_ne_zero.2 (ne_of_gt (by
      rcases (s.2.1).eq_or_lt with h | h
      · rw [← h]; linarith
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [s.2.2]) hr.le) h)))
    Complex.I_ne_zero)
  have hcont : Continuous fun p : I × ℝ => U 0 (p.2, z p.1) :=
    (U.contMDiff 0).continuous.comp (by fun_prop)
  have h5 := HasLinking.of_homotopy (k := k) ⟨_, hcont⟩
    (fun s => by
      show U 0 (2 * π, _) = U 0 (0, _)
      simpa using U.periodic 0 0 (z s))
    (fun p h => by
      obtain ⟨l, s, hs'⟩ := mem_iUnion.1 h
      rw [Subsingleton.elim l 0, ← U.core] at hs'
      exact hz p.1 (U.injective hs').2.1.symm)
    (d := n 0 * b 0 + n 1 * b 1) (by simpa [z, e] using h4)
  simpa [z] using h5

end FloerLinks.Greene

end
