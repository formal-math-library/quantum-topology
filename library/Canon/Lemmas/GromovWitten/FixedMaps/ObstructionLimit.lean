/-
Converging obstructions of assembled maps.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.FormLimit
import Canon.Lemmas.GromovWitten.FixedMaps.ObstructionFibre
import Canon.Lemmas.GromovWitten.FixedMaps.TangentFibre
import Canon.Lemmas.GromovWitten.VirtualClass.PoleLimit
import Canon.Lemmas.GromovWitten.VirtualClass.PolarVectorLimit

/-!
# Converging obstructions of assembled maps

The spaces `H¹(C, f^*O(l))` of the stable maps that are put together along one numbered graph are
the fibres of `obstructionBundle`.  We show that this respects limits of maps whose parts converge.

## Main results

* `GromovWitten.FixedMaps.tendsToObstruction_iff`
* `GromovWitten.FixedMaps.tendsToObstruction_two_iff`
* `GromovWitten.FixedMaps.hasFibres_obstructionBundle`
-/

open Filter Function Set Topology Canon.Models.RiemannSphereOnePoint GromovWitten.TorusKnotBrane
open StableMappingClass.Moduli RiemannSurface
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps

variable {g d h n a b e : ℕ} {Γ : FixedGraph g d h a b e} {m : Fin n → Fin a ⊕ Fin b}
  {A : AssembledMap Γ m} {D : ℕ → AssembledMap Γ m} {l : ℤ}

/-- The vector `0` of a curve bundle is the limit of vectors `0`. -/
theorem _root_.GromovWitten.CurveBundle.tendsToVector_zero {g n : ℕ} {ι : Type} {w : ι → ℕ}
    (V : CurveBundle g n w) {C : StableNodalCurve g n} {D : ℕ → StableNodalCurve g n}
    {h : ∀ k, C.carrier → (D k).carrier} : V.TendsToVector h (fun _ => 0) 0 :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by simp only [map_zero, tendsto_const_nhds]

/-- The differential `0` is the limit of differentials `0`. -/
theorem tendsToForm_zero {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {α : Type*}
    {Y : α → Type*} [∀ a, TopologicalSpace (Y a)] [∀ a, ChartedSpace ℂ (Y a)] {l : Filter α}
    {h : ∀ a, X → Y a} {B : Set X} :
    TendsToForm l h B (fun a => (0 : atlas ℂ (Y a) → ℂ → ℂ)) 0 := fun x _ z r φ _ _ y _ => by
  simp only [map_zero, tendsto_const_nhds]

variable {φ : ∀ v k, (A.part v).carrier → ((D k).part v).carrier} {t w : ℂ}
  {y : ∀ k, (obstructionBundle Γ m t w l).fibre (D k).part}
  {y₀ : (obstructionBundle Γ m t w l).fibre A.part}

section

variable {hl : e = 0 ∨ 0 < -l}
  (H : TendsToObstruction φ (fun k => (D k).isAssembly.obstructionEquiv hl t w (y k))
    (A.isAssembly.obstructionEquiv hl t w y₀))
  (hφ : ∀ v, IsNearLimit (A.part v) (fun k => (D k).part v) (φ v))

include H hφ

/-- The values at differentials with converging coordinates converge. -/
theorem TendsToObstruction.tendsto_sum {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    {η : ∀ k (v : {v // ¬ IsPoint Γ m v}), poleForms ((D (ψ k)).part v).node
      (((D (ψ k)).part v).mark '' endMarks Γ m v (numPoints Γ m v))}
    {η₀ : ∀ v : {v // ¬ IsPoint Γ m v}, poleForms (A.part v).node
      ((A.part v).mark '' endMarks Γ m v (numPoints Γ m v))}
    (hη : ∀ v : {v // ¬ IsPoint Γ m v}, TendsToForm atTop (fun k => φ v (ψ k))
      (range (specialPoint (A.part v))) (fun k => (η k v : atlas ℂ _ → ℂ → ℂ)) (η₀ v))
    (q : (Crossing Γ m → ℂ) × ∀ k, Finset.Ioo (0 : ℤ) (-l * (Γ.degree k : ℕ)) → ℂ) :
    Tendsto (fun k => ∑ v : CurveVertex Γ m,
        (obstructionFibreEquiv Γ m _ t w l (y (ψ k))).1 v (η k v) +
          (∑ c, q.1 c * (obstructionFibreEquiv Γ m _ t w l (y (ψ k))).2.1 c + ∑ i, ∑ r,
            q.2 i r * (obstructionFibreEquiv Γ m _ t w l (y (ψ k))).2.2 i r)) atTop
      (𝓝 (∑ v : CurveVertex Γ m, (obstructionFibreEquiv Γ m _ t w l y₀).1 v (η₀ v) +
        (∑ c, q.1 c * (obstructionFibreEquiv Γ m _ t w l y₀).2.1 c + ∑ i, ∑ r,
          q.2 i r * (obstructionFibreEquiv Γ m _ t w l y₀).2.2 i r))) := by
  let F (A : AssembledMap Γ m) := LinearEquiv.ofBijective _
    (A.isAssembly.bijective_formCoordinates hl)
  have hF (A : AssembledMap Γ m) p : A.isAssembly.formCoordinates (-l) ((F A).symm p) = p :=
    (F A).apply_symm_apply p
  have h1 := H ψ hψ (fun k => (F (D (ψ k))).symm (η k, q)) ((F A).symm (η₀, q))
    ((tendsToLineForm_iff fun v _ => (hφ v).comp hψ).2 ⟨fun v => ?_, ?_⟩)
  · simpa only [IsAssembly.obstructionEquiv_apply, hF] using h1
  · simp only [hF]
    exact hη v
  · simp only [hF]
    exact tendsto_const_nhds

/-- The components at the curves of the vertices converge. -/
theorem TendsToObstruction.tendsToVector_curve (v : CurveVertex Γ m) :
    (poleBundle _ (endMarks Γ m v _)).dual.TendsToVector (φ v)
      (fun k => (obstructionFibreEquiv Γ m _ t w l (y k)).1 v)
      ((obstructionFibreEquiv Γ m _ t w l y₀).1 v) := by
  classical
  refine (CurveBundle.tendsToVector_dual_iff (hφ v)).2 fun ψ hψ
    (ω : ∀ k, poleForms ((D (ψ k)).part v).node
      (((D (ψ k)).part v).mark '' endMarks Γ m v (numPoints Γ m v)))
    (ω₀ : poleForms (A.part v).node ((A.part v).mark '' endMarks Γ m v (numPoints Γ m v))) hω => ?_
  have h1 := H.tendsto_sum hφ hψ (η := fun k => Pi.single v (ω k)) (η₀ := Pi.single v ω₀)
    (fun v' => ?_) 0
  · have h2 (A : AssembledMap Γ m) (y : (obstructionBundle Γ m t w l).fibre A.part) (ω) :
        ∑ v', (obstructionFibreEquiv Γ m A.part t w l y).1 v' (Pi.single v ω v') =
          (obstructionFibreEquiv Γ m A.part t w l y).1 v ω := by
      rw [Finset.sum_eq_single_of_mem v (Finset.mem_univ v) fun v' _ hv => by
        rw [Pi.single_eq_of_ne hv, map_zero], Pi.single_eq_same]
    simp only [h2, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
      add_zero] at h1
    exact h1
  · obtain rfl | hv := eq_or_ne v' v
    · simp only [Pi.single_eq_same]
      exact tendsToForm_of_tendsToVector ((hφ _).comp hψ) hω
    · simp only [Pi.single_eq_of_ne hv]
      exact tendsToForm_zero

/-- The other components converge. -/
theorem TendsToObstruction.tendsto_snd : Tendsto
    (fun k => (obstructionFibreEquiv Γ m _ t w l (y k)).2) atTop
      (𝓝 (obstructionFibreEquiv Γ m _ t w l y₀).2) := by
  classical
  have h1 := H.tendsto_sum hφ strictMono_id (η := fun _ _ => 0) (η₀ := fun _ => 0)
    fun v => tendsToForm_zero
  simp only [map_zero, Finset.sum_const_zero, zero_add] at h1
  refine Tendsto.prodMk_nhds (tendsto_pi_nhds.2 fun c => ?_)
    (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun r => ?_)
  · have h2 (z : Crossing Γ m → ℂ) : ∑ c', (Pi.single c 1 : Crossing Γ m → ℂ) c' * z c' = z c := by
      simp [Pi.single_apply]
    have h3 := h1 (Pi.single c 1, 0)
    simp only [h2, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at h3
    exact h3
  · have h2 (z : ∀ i, Finset.Ioo (0 : ℤ) (-l * (Γ.degree i : ℕ)) → ℂ) : ∑ i', ∑ r',
        (Pi.single i (Pi.single r 1) : ∀ i, Finset.Ioo (0 : ℤ) (-l * (Γ.degree i : ℕ)) → ℂ) i' r' *
          z i' r' = z i r := by
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun i' _ h => by
        simp [Pi.single_eq_of_ne h], Pi.single_eq_same]
      simp [Pi.single_apply]
    have h3 := h1 (0, Pi.single i (Pi.single r 1))
    simp only [h2, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add] at h3
    exact h3

end

/-- **Elements of the spaces `H¹(C, f^*O(l))` converge** exactly when they do so as vectors of
`obstructionBundle`. -/
theorem tendsToObstruction_iff (hl : e = 0 ∨ 0 < -l)
    (hφ : ∀ v, IsNearLimit (A.part v) (fun k => (D k).part v) (φ v)) :
    TendsToObstruction φ (fun k => (D k).isAssembly.obstructionEquiv hl t w (y k))
        (A.isAssembly.obstructionEquiv hl t w y₀) ↔
      (obstructionBundle Γ m t w l).TendsToVector φ y y₀ := by
  have hline (v) {x : ℕ → Unit → ℂ} {x₀ : Unit → ℂ} : (CurveBundle.trivial (Γ.genus v : ℕ)
      (numPoints Γ m v) fun _ : Unit => 1).TendsToVector (φ v) x x₀ ↔
        Tendsto (fun k => x k ()) atTop (𝓝 (x₀ ())) := by
    rw [CurveBundle.tendsToVector_trivial_iff (hφ v), tendsto_pi_nhds]
    exact ⟨fun h => h (), fun h _ => h⟩
  refine ⟨fun H => ?_, fun H ψ hψ θ θ₀ hθ => ?_⟩
  · have h1 := H.tendsto_snd hφ
    rintro (⟨_ | _, v⟩)
    · exact H.tendsToVector_curve hφ v.1
    · obtain ⟨_ | _, v⟩ := v
      · obtain ⟨v, ⟨⟩⟩ := v
        obtain ⟨c, rfl⟩ := (crossingEquiv Γ m).surjective v
        exact (hline _).2 (tendsto_pi_nhds.1 ((continuous_fst.tendsto _).comp h1) c)
      · obtain ⟨k, r, ⟨⟩⟩ := v
        exact (hline _).2 (tendsto_pi_nhds.1 (tendsto_pi_nhds.1
          ((continuous_snd.tendsto _).comp h1) k) r)
  · obtain ⟨h1, h2⟩ := (tendsToLineForm_iff fun v _ => (hφ v).comp hψ).1 hθ
    simp only [IsAssembly.obstructionEquiv_apply]
    have h3 := (continuous_fst.tendsto _).comp h2
    have h4 := (continuous_snd.tendsto _).comp h2
    refine (tendsto_finsetSum _ fun v _ => ?_).add ((tendsto_finsetSum _ fun c _ => ?_).add
      (tendsto_finsetSum _ fun k _ => tendsto_finsetSum _ fun r _ => ?_))
    · exact (CurveBundle.tendsToVector_dual_iff (V := poleBundle _ (endMarks Γ m v.1 _))
        (hφ v)).1 (H ⟨false, v, ()⟩) ψ hψ _ _
          (tendsToVector_of_tendsToForm ((hφ v).comp hψ) (finite_range _) (h1 v))
    · exact (tendsto_pi_nhds.1 h3 c).mul (((hline _).1
        (H ⟨true, false, crossingEquiv Γ m c, ()⟩)).comp hψ.tendsto_atTop)
    · exact (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h4 k) r).mul
        (((hline _).1 (H ⟨true, true, k, r, ()⟩)).comp hψ.tendsto_atTop)

variable (Γ m) in
/-- **The spaces `H¹(C, f^*O(l))`** are the fibres of `obstructionBundle`. -/
theorem hasFibres_obstructionBundle {l : ℤ} (hl : e = 0 ∨ l < 0) (t w : ℂ) :
    (obstructionBundle Γ m t w l).HasFibres (.obstructions Γ m t w l) := by
  have hl : e = 0 ∨ 0 < -l := hl.imp_right neg_pos.2
  have h1 (A : AssembledMap Γ m) (φ : Module.Dual ℂ (lineForms _ A.map.toFun (-l))) :
      A.isAssembly.obstructionEquiv hl t w ((A.isAssembly.obstructionEquiv hl t w).symm φ) = φ :=
    LinearEquiv.apply_symm_apply _ φ
  exact ⟨fun A => (A.isAssembly.obstructionEquiv hl t w).symm, fun A φ =>
    (LinearEquiv.symm_apply_eq _).2 (Eq.symm ((A.isAssembly.obstructionEquiv_torusAction hl
      (A.isTorusField t) (A.isRotation t).eq_zero w _).trans (congrArg _ (h1 A φ)))),
    fun {A A'} I φ => (LinearEquiv.symm_apply_eq _).2 (Eq.symm
      ((A.isAssembly.obstructionEquiv_map A'.isAssembly hl t w I.isIso I.isNodalIso I.domain_curve
        I.domain_cover _).trans (congrArg _ (h1 A φ)))),
    fun {A D h} H x x₀ => (iff_of_eq (congrArg₂ (TendsToObstruction h)
      (funext fun k => (h1 (D k) (x k)).symm) (h1 A x₀).symm)).trans (tendsToObstruction_iff hl H)⟩

/-- Differentials with values in a line bundle of negative degree converge exactly when the regular
differentials on the curves at the vertices do. -/
theorem tendsToLineForm_iff_of_neg {l : ℤ} (hl : l < 0)
    (hφ : ∀ v, ¬ IsPoint Γ m v → IsNearLimit (A.part v) (fun k => (D k).part v) (φ v))
    {θ : ∀ k, lineForms (D k).map.curve.node (D k).map.toFun l}
    {θ₀ : lineForms A.map.curve.node A.map.toFun l} :
    TendsToLineForm φ θ θ₀ ↔ ∀ v : CurveVertex Γ m, (hodgeBundle _ _).TendsToVector (φ v)
      (fun k => (D k).isAssembly.regularCoordinates (.inr hl) (θ k) v)
      (A.isAssembly.regularCoordinates (.inr hl) θ₀ v) := by
  have h0 (A : AssembledMap Γ m) (θ : lineForms A.map.curve.node A.map.toFun l) :
      (A.isAssembly.formCoordinates l θ).2 = 0 :=
    Prod.ext (funext fun c => A.isAssembly.endResidue_eq_zero_of_neg θ hl c.1.1)
      (funext₂ fun k r => absurd (Finset.mem_Ioo.1 r.2) fun h => (h.1.trans h.2).not_gt
        (mul_neg_of_neg_of_pos hl (Int.natCast_pos.2 (Γ.degree_pos k))))
  have h1 (A : AssembledMap Γ m) (θ : lineForms A.map.curve.node A.map.toFun l)
      (v : CurveVertex Γ m) : (A.isAssembly.formCoordinates l θ).1 v = poleSum
        (endMarks Γ m v _) (A.part v) (A.isAssembly.regularCoordinates (.inr hl) θ v, 0) := by
    rw [poleSum_apply]
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
    exact (A.isAssembly.toPoleForms_regularCoordinates (.inr hl) θ v).symm
  rw [tendsToLineForm_iff hφ]
  simp only [h0, h1, tendsto_const_nhds, and_true]
  refine forall_congr' fun v => ⟨fun h => ((tendsToVector_poleSum_iff (hφ v v.2)).1
    (tendsToVector_of_tendsToForm (hφ v v.2) (finite_range _) h)).1, fun h =>
      tendsToForm_of_tendsToVector (hφ v v.2) ((tendsToVector_poleSum_iff (hφ v v.2)).2
        ⟨h, tendsto_const_nhds⟩)⟩

/-- **Elements of the spaces `H¹(C, f^*O(2))` converge** exactly when they do so as vectors of
`tangentObstruction`. -/
theorem tendsToObstruction_two_iff (t : ℂ)
    (hφ : ∀ v, IsNearLimit (A.part v) (fun k => (D k).part v) (φ v))
    {x : ∀ k, Module.Dual ℂ (lineForms (D k).map.curve.node (D k).map.toFun (-2))}
    {x₀ : Module.Dual ℂ (lineForms A.map.curve.node A.map.toFun (-2))} :
    TendsToObstruction φ x x₀ ↔ (tangentObstruction Γ m t).TendsToVector φ
      (fun k => (D k).isAssembly.tangentEquiv t (x k)) (A.isAssembly.tangentEquiv t x₀) := by
  classical
  have hneg : (-2 : ℤ) < 0 := by norm_num
  refine ⟨fun H v => (CurveBundle.tendsToVector_dual_iff (V := hodgeBundle _ _) (hφ _)).2 fun ψ hψ
    (ω : ∀ k, regularOneForms ((D (ψ k)).part v.1).node)
    (ω₀ : regularOneForms (A.part v.1).node) hω => ?_, fun H ψ hψ θ θ₀ hθ => ?_⟩
  · refine H ψ hψ (fun k => (D (ψ k)).isAssembly.regularEquiv.symm (Pi.single v.1 (ω k)))
      (A.isAssembly.regularEquiv.symm (Pi.single v.1 ω₀))
      ((tendsToLineForm_iff_of_neg hneg fun v _ => (hφ v).comp hψ).2 fun v' => ?_)
    have h1 (A : AssembledMap Γ m) (p) : A.isAssembly.regularCoordinates (.inr hneg)
        (A.isAssembly.regularEquiv.symm p) = p := A.isAssembly.regularEquiv.apply_symm_apply p
    simp only [h1]
    obtain rfl | hv := eq_or_ne v' v.1
    · simp only [Pi.single_eq_same]
      exact hω
    · simp only [Pi.single_eq_of_ne hv]
      exact (hodgeBundle _ _).tendsToVector_zero
  · let q (A : AssembledMap Γ m) (x : Module.Dual ℂ (lineForms A.map.curve.node A.map.toFun (-2)))
        (v : CurveVertex Γ m) : Module.Dual ℂ (regularOneForms (A.part v).node) :=
      A.isAssembly.tangentEquiv t x ⟨v, ()⟩
    have h1 (A : AssembledMap Γ m) (x : Module.Dual ℂ (lineForms A.map.curve.node A.map.toFun (-2)))
        (θ : lineForms A.map.curve.node A.map.toFun (-2)) :
        x θ = ∑ v, q A x v (A.isAssembly.regularCoordinates (.inr hneg) θ v) := by
      have h2 := congrArg (fun p => x (A.isAssembly.regularEquiv.symm p))
        (Finset.univ_sum_single (A.isAssembly.regularCoordinates (.inr hneg) θ))
      simp only [map_sum] at h2
      exact ((congrArg x (A.isAssembly.regularEquiv.symm_apply_apply θ)).symm.trans h2.symm)
    simp only [h1]
    exact tendsto_finsetSum _ fun v _ => (CurveBundle.tendsToVector_dual_iff
      (V := hodgeBundle _ _) (hφ v)).1 (H ⟨v, ()⟩) ψ hψ _ _
        ((tendsToLineForm_iff_of_neg hneg fun v _ => (hφ v).comp hψ).1 hθ v)

end GromovWitten.FixedMaps
