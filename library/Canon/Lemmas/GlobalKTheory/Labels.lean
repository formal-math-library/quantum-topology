import Canon.AlgebraicTopology.KTheory.Global.Connective.Configuration
import Canon.AlgebraicTopology.Spectrum.Orthogonal.SmashProduct
import Canon.Lemmas.AlgebraicTopology.Spectrum.OrthogonalHom
import Mathlib.Topology.Instances.Matrix

/-!
# Continuity of the operations on labels

The action of the orthogonal group on a sphere and the join of two spheres are continuous, and
both are inverse to the operations by which the labels are pulled back.
-/

open OnePoint Topology Set
open scoped Matrix

noncomputable section

namespace GlobalKTheory

/-- A map into a one-point compactification is continuous when open sets have open preimages and
compact sets closed ones. -/
theorem continuous_to_onePoint {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    {f : Y → OnePoint X} (hopen : ∀ U : Set X, IsOpen U → IsOpen (f ⁻¹' ((↑) '' U)))
    (hclosed : ∀ C : Set X, IsCompact C → IsClosed (f ⁻¹' ((↑) '' C))) : Continuous f := by
  refine continuous_def.2 fun s hs => ?_
  by_cases h : ∞ ∈ s
  · have hc := ((OnePoint.isOpen_iff_of_mem h).1 hs).2
    have e : f ⁻¹' s = (f ⁻¹' ((↑) '' (((↑) : X → OnePoint X) ⁻¹' s)ᶜ))ᶜ := by
      ext y
      simp only [mem_preimage, mem_compl_iff, mem_image]
      refine ⟨fun hy ⟨x, hx, hxy⟩ => hx (hxy ▸ hy), fun hy => ?_⟩
      by_contra hn
      obtain ⟨x, hx⟩ := OnePoint.ne_infty_iff_exists.1 (fun hi : f y = ∞ => hn (hi ▸ h))
      exact hy ⟨x, fun hxs => hn (hx ▸ hxs), hx⟩
    rw [e]
    exact (hclosed _ hc).isOpen_compl
  · have e : s = ((↑) '' ((↑) ⁻¹' s : Set X) : Set (OnePoint X)) := by
      refine (image_preimage_eq_of_subset fun y hy => ?_).symm
      obtain ⟨x, hx⟩ := OnePoint.ne_infty_iff_exists.1 (fun hi : y = ∞ => h (hi ▸ hy))
      exact ⟨x, hx⟩
    rw [e]
    exact hopen _ ((OnePoint.isOpen_iff_of_notMem h).1 hs)

variable {n p k : ℕ}

/-- The orthogonal group acts continuously on the sphere. -/
theorem continuous_sphere_act (n : ℕ) :
    Continuous fun x : Matrix.orthogonalGroup (Fin n) ℝ × OnePoint (Fin n → ℝ) =>
      OnePoint.map (x.1.1 *ᵥ ·) x.2 := by
  have := OrthogonalSpectrum.compactSpace_orthogonalGroup n
  set g : Matrix.orthogonalGroup (Fin n) ℝ × (Fin n → ℝ) → Fin n → ℝ := fun y => y.1.1 *ᵥ y.2
  have hg : Continuous g :=
    (continuous_subtype_val.comp continuous_fst).matrix_mulVec continuous_snd
  have e : ∀ U : Set (Fin n → ℝ),
      (fun x : Matrix.orthogonalGroup (Fin n) ℝ × OnePoint (Fin n → ℝ) =>
        OnePoint.map (x.1.1 *ᵥ ·) x.2) ⁻¹' ((↑) '' U) =
      Prod.map id ((↑) : (Fin n → ℝ) → OnePoint _) '' (g ⁻¹' U) := by
    intro U
    ext ⟨A, v⟩
    constructor
    · rintro ⟨u, hu, huv⟩
      induction v using OnePoint.rec with
      | infty => exact absurd huv (OnePoint.coe_ne_infty _)
      | coe v => exact ⟨(A, v), by simpa [g, ← OnePoint.coe_injective huv] using hu, rfl⟩
    · rintro ⟨⟨B, w⟩, hw, hBw⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hBw
      exact ⟨_, hw, rfl⟩
  refine continuous_to_onePoint (fun U hU => ?_) fun C hC => ?_
  · rw [e]
    exact (IsOpenMap.id.prodMap OnePoint.isOpenEmbedding_coe.isOpenMap) _ (hU.preimage hg)
  · rw [e]
    have hc : g ⁻¹' C = (fun y : Matrix.orthogonalGroup (Fin n) ℝ × (Fin n → ℝ) =>
        (y.1, (y.1⁻¹).1 *ᵥ y.2)) '' (univ ×ˢ C) := by
      ext ⟨A, w⟩
      constructor
      · intro hw
        exact ⟨(A, A.1 *ᵥ w), ⟨mem_univ _, hw⟩, Prod.ext rfl (by
          show (A⁻¹).1 *ᵥ (A.1 *ᵥ w) = w
          rw [Matrix.mulVec_mulVec, ← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one,
            Matrix.one_mulVec])⟩
      · rintro ⟨⟨B, u⟩, hu, hBu⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hBu
        show B.1 *ᵥ ((B⁻¹).1 *ᵥ u) ∈ C
        rw [Matrix.mulVec_mulVec, ← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one,
          Matrix.one_mulVec]
        exact hu.2
    rw [hc]
    exact (((isCompact_univ.prod hC).image (continuous_fst.prodMk
      ((continuous_subtype_val.comp (continuous_inv.comp continuous_fst)).matrix_mulVec
        continuous_snd))).image (continuous_id.prodMap OnePoint.continuous_coe)).isClosed

/-- The join of two spheres is continuous. -/
theorem continuous_sphereJoin (h : n + p = k) :
    Continuous fun x : OnePoint (Fin n → ℝ) × OnePoint (Fin p → ℝ) =>
      OrthogonalSpectrum.sphereJoin h x.1 x.2 := by
  subst h
  set g : (Fin n → ℝ) × (Fin p → ℝ) → Fin (n + p) → ℝ := fun y => Fin.append y.1 y.2
  have hg : Continuous g := continuous_pi fun i => by
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · simp only [g, Fin.append_left]; exact (continuous_apply a).comp continuous_fst
    · simp only [g, Fin.append_right]; exact (continuous_apply b).comp continuous_snd
  set s : (Fin (n + p) → ℝ) → (Fin n → ℝ) × (Fin p → ℝ) :=
    fun w => (w ∘ Fin.castAdd p, w ∘ Fin.natAdd n)
  have hs : Continuous s :=
    (continuous_pi fun a => continuous_apply _).prodMk (continuous_pi fun b => continuous_apply _)
  have e : ∀ U : Set (Fin (n + p) → ℝ),
      (fun x : OnePoint (Fin n → ℝ) × OnePoint (Fin p → ℝ) =>
        OrthogonalSpectrum.sphereJoin rfl x.1 x.2) ⁻¹' ((↑) '' U) =
      Prod.map (↑) (↑) '' (g ⁻¹' U) := by
    intro U
    ext ⟨v, w⟩
    constructor
    · rintro ⟨u, hu, huv⟩
      induction v using OnePoint.rec with
      | infty => exact absurd huv (OnePoint.coe_ne_infty _)
      | coe v =>
        induction w using OnePoint.rec with
        | infty => exact absurd huv (OnePoint.coe_ne_infty _)
        | coe w =>
          refine ⟨(v, w), ?_, rfl⟩
          have := OnePoint.coe_injective huv
          subst this
          simpa [g] using hu
    · rintro ⟨⟨a, b⟩, hab, hvw⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hvw
      exact ⟨_, hab, by simp [g, OrthogonalSpectrum.sphereJoin]⟩
  refine continuous_to_onePoint (fun U hU => ?_) fun C hC => ?_
  · rw [e]
    exact (OnePoint.isOpenEmbedding_coe.isOpenMap.prodMap OnePoint.isOpenEmbedding_coe.isOpenMap)
      _ (hU.preimage hg)
  · rw [e]
    have hc : g ⁻¹' C = s '' C := by
      ext ⟨v, w⟩
      constructor
      · intro hvw
        exact ⟨_, hvw, Prod.ext (funext fun a => Fin.append_left v w a)
          (funext fun b => Fin.append_right v w b)⟩
      · rintro ⟨u, hu, hus⟩
        rw [mem_preimage, ← hus]
        simp only [g, s, Fin.append_castAdd_natAdd (f := u), Function.comp_def]
        exact hu
    rw [hc]
    exact ((hC.image hs).image (OnePoint.continuous_coe.prodMap OnePoint.continuous_coe)).isClosed

/-- The pullback of labels is the preimage under the action. -/
theorem map_eq_iff_pullLabel (A : Matrix.orthogonalGroup (Fin n) ℝ) (v w : OnePoint (Fin n → ℝ)) :
    OnePoint.map (A.1 *ᵥ ·) v = w ↔ pullLabel A w = v := by
  have h1 : A.1ᵀ * A.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 A.2
  have h2 : A.1 * A.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 A.2
  constructor <;> rintro rfl
  · induction v using OnePoint.rec with
    | infty => rfl
    | coe v =>
      exact congrArg OnePoint.some (by simp [Matrix.mulVec_mulVec, h1] : A.1ᵀ *ᵥ (A.1 *ᵥ v) = v)
  · induction w using OnePoint.rec with
    | infty => rfl
    | coe w =>
      exact congrArg OnePoint.some (by simp [Matrix.mulVec_mulVec, h2] : A.1 *ᵥ (A.1ᵀ *ᵥ w) = w)

/-- The join is the inverse of the decomposition, off the basepoint. -/
theorem sphereJoin_eq_iff (h : n + p = k) (u : OnePoint (Fin n → ℝ)) (v : OnePoint (Fin p → ℝ))
    {w : OnePoint (Fin k → ℝ)} (hw : w ≠ ∞) :
    OrthogonalSpectrum.sphereJoin h u v = w ↔ splitLabel h w = (u, v) := by
  subst h
  induction w using OnePoint.rec with
  | infty => exact absurd rfl hw
  | coe w =>
    constructor
    · intro hj
      induction u using OnePoint.rec with
      | infty => exact absurd hj.symm (OnePoint.coe_ne_infty _)
      | coe u =>
        induction v using OnePoint.rec with
        | infty => exact absurd hj.symm (OnePoint.coe_ne_infty _)
        | coe v =>
          have e := OnePoint.coe_injective hj
          subst e
          exact Prod.ext (congrArg OnePoint.some (funext fun a => Fin.append_left u v a))
            (congrArg OnePoint.some (funext fun b => Fin.append_right u v b))
    · intro hs
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs.symm
      exact congrArg OnePoint.some (by
        funext i
        exact congrFun (Fin.append_castAdd_natAdd (f := w)) i)

end GlobalKTheory
