import Canon.Lemmas.FurtherNotions.FermionTwist.LocalSystem.Identities
import Mathlib.RingTheory.IsTensorProduct

/-!
# Universal properties of the families of local systems

## Main results

* `FurtherNotions.LocalSystem.isFreeOn_flat`: a flat section that is a basis of every fibre is one of
  the family.
* `FurtherNotions.LocalSystem.Mul.isTensor_bilinear`,
  `FurtherNotions.LocalSystem.Mul.isTensorOver_bilinear`: tensor products of the fibres give tensor
  products of families.
-/

open TopologicalSpace Set Filter TensorProduct
open scoped Topology

noncomputable section

universe u

namespace FurtherNotions.LocalSystem

open Supermanifold ModuleSheaf

variable {S : Supermanifold.{u}} {U V : Opens S.space}

/-- If the flat section `e` is a basis of every fibre, then the family is free on it. -/
theorem isFreeOn_flat {L : LocalSystem S} (e : L.FlatSection ⊤)
    (h : ∀ s x, ∃! c : ℝ, c • e.1 ⟨s, trivial⟩ = x) : L.sheaf.IsFreeOn (L.flat e) := by
  let i (s : S.space) : ℝ ≃ₗ[ℝ] L.fibre s :=
    .ofBijective (LinearMap.toSpanSingleton ℝ _ (e.1 ⟨s, trivial⟩))
      ((Function.bijective_iff_existsUnique _).2 (h s))
  let l : L.FlatForm ⊤ := ⟨fun s => (i s).symm.toLinearMap, fun s => (e.2 s).mono fun t ht x => by
    obtain ⟨c, rfl⟩ := (i s).surjective x
    refine (i t).symm_apply_eq.2 (Eq.trans ?_ (congrArg (i t) ((i s).symm_apply_apply c).symm))
    exact (map_smul _ c _).trans (congrArg (c • ·) ht)⟩
  have hl (s : S.space) : l.1 ⟨s, trivial⟩ (e.1 ⟨s, trivial⟩) = 1 :=
    (i s).symm_apply_eq.2 (one_smul ℝ _).symm
  intro U
  let := functionsTopology S U
  let g : L.sheaf.sections U →ₗ[ℝ] S.functions U := value le_rfl (l.restrict le_top)
  have h₁ : g (L.flat (e.restrict le_top)) = 1 :=
    (locallyConstant_eq fun t => hl t.1).trans (map_one (algebraMap ℝ (S.functions U)))
  have h₂ (x : L.sheaf.sections U) : g x • L.flat (e.restrict (le_top : U ≤ ⊤)) = x := by
    refine ext_value fun V hV m => (functionsSheaf S).ext_near fun s hs => ?_
    set c := m.1 ⟨s, hs⟩ (e.1 ⟨s, trivial⟩)
    obtain ⟨W, hW, hs', hm⟩ := exists_opens (FlatForm.eventually_eq (s := ⟨s, hs⟩) (l := m)
      (l' := (c • l).restrict le_top) (LinearMap.ext fun x => by
        obtain ⟨r, rfl⟩ := (i s).surjective x
        exact (map_smul (m.1 ⟨s, hs⟩) r _).trans ((mul_comm r c).trans
          (congrArg (c * ·) ((i s).symm_apply_apply r).symm))))
    have hm' : m.restrict hW = c • l.restrict le_top := Subtype.ext (funext hm)
    have hc : value (hW.trans hV) (m.restrict hW) (L.flat (e.restrict (le_top : U ≤ ⊤))) =
        algebraMap ℝ (S.functions W) c := locallyConstant_eq fun t =>
      (LinearMap.congr_fun (hm t) _).trans ((congrArg (c * ·) (hl t.1)).trans (mul_one c))
    refine ⟨W, hW, hs', ?_⟩
    rw [restrict_value, restrict_value, value_smul, hc, hm', map_smul, LinearMap.smul_apply]
    refine Eq.trans ?_
      (congrArg (c • ·) (restrict_value le_rfl (hW.trans hV) (l.restrict le_top) x))
    exact (Algebra.commutes c (S.restrict (hW.trans hV) (g x))).symm.trans
      (Algebra.smul_def c _).symm
  refine isHomeomorph_iff_exists_inverse.2 ⟨?_, g, fun a => ?_, h₂, ?_⟩
  · exact (L.sheaf.continuous_smul U).comp (continuous_id.prodMk continuous_const)
  · exact (congrArg₂ (· • ·) (S.restrict_refl U a) h₁).trans (mul_one a)
  · exact continuous_value _ _

namespace Mul

variable {A L₂ L₁ L : LocalSystem S} (m : Mul L₂ L₁ L) {N : ModuleSheaf S}

/-- The value of a bilinear map on the flat extensions of the elements of two fibres. -/
def onTensor (b : Bilinear L₂.sheaf L₁.sheaf N) (s : S.space) :
    L₂.fibre s ⊗[ℝ] L₁.fibre s →ₗ[ℝ] N.sections (L₂.near s ⊓ L₁.near s) :=
  TensorProduct.lift ((b.app _).compl₁₂
    (L₂.flat.comp ((FlatSection.restrict inf_le_left).comp (L₂.extend s)))
    (L₁.flat.comp ((FlatSection.restrict inf_le_right).comp (L₁.extend s))))

theorem eqNear_bilinear (b : Bilinear L₂.sheaf L₁.sheaf N) {s : S.space} (e₂ : L₂.FlatSection U)
    (e₁ : L₁.FlatSection U) (hs : s ∈ U) : EqNear N s (b.app U (L₂.flat e₂) (L₁.flat e₁))
      (onTensor b s (e₂.1 ⟨s, hs⟩ ⊗ₜ e₁.1 ⟨s, hs⟩)) := by
  obtain ⟨V, h, k, hs', h₂⟩ := eqNear_flat hs ⟨L₂.mem_near s, L₁.mem_near s⟩
    (e' := (L₂.extend s (e₂.1 ⟨s, hs⟩)).restrict (inf_le_left : L₂.near s ⊓ L₁.near s ≤ _))
    (L₂.move_self _ _).symm
  obtain ⟨W, i, h', k', hs'', h₁⟩ := (eqNear_flat hs ⟨L₂.mem_near s, L₁.mem_near s⟩
    (e' := (L₁.extend s (e₁.1 ⟨s, hs⟩)).restrict (inf_le_right : L₂.near s ⊓ L₁.near s ≤ _))
    (L₁.move_self _ _).symm).mono hs'
  have h₂' := congrArg (L₂.sheaf.restrict i) h₂
  rw [L₂.sheaf.restrict_restrict, L₂.sheaf.restrict_restrict] at h₂'
  exact ⟨W, h', k', hs'', (b.natural _ _ _).symm.trans
    ((congrArg₂ (fun x y => b.app W x y) h₂' h₁).trans (b.natural _ _ _))⟩

theorem mem_near_inf (L₂ L₁ : LocalSystem S) (s : S.space) : s ∈ L₂.near s ⊓ L₁.near s :=
  ⟨L₂.mem_near s, L₁.mem_near s⟩

theorem eqNear_onTensor (b : Bilinear L₂.sheaf L₁.sheaf N) {s t : S.space}
    (ht : t ∈ L₂.near s ⊓ L₁.near s) (z : L₂.fibre s ⊗[ℝ] L₁.fibre s) :
    EqNear N t (onTensor b s z) (onTensor b t (map (L₂.move s t) (L₁.move s t) z)) := by
  induction z with
  | zero =>
    rw [map_zero, map_zero, map_zero]
    exact .zero ht (mem_near_inf L₂ L₁ t)
  | tmul x y => exact eqNear_bilinear b _ _ ht
  | add z z' h h' =>
    rw [map_add, map_add, map_add]
    exact h.add h'

theorem eqNear_parity_onTensor (b : Bilinear L₂.sheaf L₁.sheaf N) {s : S.space}
    (z : L₂.fibre s ⊗[ℝ] L₁.fibre s) :
    EqNear N s (N.parity _ (onTensor b s z))
      (onTensor b s (map (L₂.parity s) (L₁.parity s) z)) := by
  induction z with
  | zero =>
    rw [map_zero, map_zero, map_zero, map_zero]
    exact .refl _ (mem_near_inf L₂ L₁ s)
  | tmul x y =>
    have h := eqNear_bilinear b ((L₂.extend s x).restrict inf_le_left).flip
      ((L₁.extend s y).restrict inf_le_right).flip (mem_near_inf L₂ L₁ s)
    rw [← parity_flat, ← parity_flat, ← b.app_parity] at h
    exact (congrArg (fun z => EqNear N s _ (onTensor b s z))
      (congrArg₂ (fun x y => L₂.parity s x ⊗ₜ[ℝ] L₁.parity s y) (L₂.move_self s x)
        (L₁.move_self s y))).mp h
  | add z z' h h' =>
    rw [map_add, map_add, map_add, map_add]
    exact h.add h'

/-- If the fibres of `L` are quotients of the tensor products of those of `L₂` and `L₁`, then a
bilinear map that vanishes on the kernels factors through the product. -/
theorem existsUnique_operator_of_ker (hs : ∀ s, Function.Surjective (TensorProduct.lift (m.app s)))
    (b : Bilinear L₂.sheaf L₁.sheaf N) (hb : ∀ s z, TensorProduct.lift (m.app s) z = 0 →
      EqNear N s (onTensor b s z) (0 : N.sections (L₂.near s ⊓ L₁.near s))) :
    ∃! F : Operator L.sheaf N, ∀ U x y, F.app U (m.bilinear.app U x y) = b.app U x y := by
  choose σ hσ using fun s => (TensorProduct.lift (m.app s)).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 (hs s))
  have hσ' (s) (x : L.fibre s) : TensorProduct.lift (m.app s) (σ s x) = x :=
    LinearMap.congr_fun (hσ s) x
  have hq (s) (z : L₂.fibre s ⊗[ℝ] L₁.fibre s) : EqNear N s (onTensor b s z)
      ((onTensor b s).comp (σ s) (TensorProduct.lift (m.app s) z)) := by
    have h := (hb s (z - σ s (TensorProduct.lift (m.app s) z)) (by rw [map_sub, hσ', sub_self])).add
      (.refl (onTensor b s (σ s (TensorProduct.lift (m.app s) z))) (mem_near_inf L₂ L₁ s))
    rwa [← map_add, sub_add_cancel, zero_add] at h
  obtain ⟨F, hF, hu⟩ := existsUnique_operator (q := fun s => (onTensor b s).comp (σ s))
    (mem_near_inf L₂ L₁) (fun s => by
      filter_upwards [m.app_move s, (L₂.near s ⊓ L₁.near s).2.mem_nhds (mem_near_inf L₂ L₁ s)]
        with t hm ht x
      have h := LinearMap.congr_fun (TensorProduct.ext' (g := (TensorProduct.lift (m.app t)).comp
        (map (L₂.move s t) (L₁.move s t))) (h := (L.move s t).comp (TensorProduct.lift (m.app s)))
          fun x y => (hm x y).symm) (σ s x)
      refine (eqNear_onTensor b ht (σ s x)).trans ?_
      have h' := hq t (map (L₂.move s t) (L₁.move s t) (σ s x))
      rw [← LinearMap.comp_apply (TensorProduct.lift _), h, LinearMap.comp_apply (L.move s t),
        hσ'] at h'
      exact h') fun s x => by
      have h := LinearMap.congr_fun (TensorProduct.ext' (g := (TensorProduct.lift (m.app s)).comp
        (map (L₂.parity s) (L₁.parity s))) (h := (L.parity s).comp (TensorProduct.lift (m.app s)))
          fun x y => (m.app_parity s x y).symm) (σ s x)
      have h' := hq s (map (L₂.parity s) (L₁.parity s) (σ s x))
      rw [← LinearMap.comp_apply (TensorProduct.lift _), h, LinearMap.comp_apply (L.parity s),
        hσ'] at h'
      exact (eqNear_parity_onTensor b (σ s x)).trans h'
  have h₀ {U : Opens S.space} (e₂ : L₂.FlatSection U) (e₁ : L₁.FlatSection U) :
      F.app U (m.bilinear.app U (L₂.flat e₂) (L₁.flat e₁)) = b.app U (L₂.flat e₂) (L₁.flat e₁) := by
    rw [m.bilinear_flat]
    exact (hF U _).eq fun s => (eqNear_bilinear b e₂ e₁ s.2).trans (hq s _)
  have h₁ {U : Opens S.space} (e : L₂.FlatSection U) (y : L₁.sheaf.sections U) :
      F.app U (m.bilinear.app U (L₂.flat e) y) = b.app U (L₂.flat e) y := by
    refine ext_flat (f := .id S) (N := N)
      (F := fun V hV =>
        ((F.app V).comp (m.bilinear.app V (L₂.flat (e.restrict hV)))).toAddMonoidHom)
      (G := fun V hV => (b.app V (L₂.flat (e.restrict hV))).toAddMonoidHom) (fun h hV y => ?_)
        (fun h hV y => (b.natural h _ y).symm) (fun V hV c e' => ?_) y
    · exact (F.natural h _).symm.trans (congrArg (F.app _) (m.bilinear.natural h _ y).symm)
    · change F.app V (m.bilinear.app V _ (c • L₁.flat e')) = b.app V _ (c • L₁.flat e')
      rw [m.bilinear.app_smul_right, b.app_smul_right, map_add, F.map_smul, F.map_smul,
        parity_flat, h₀, h₀]
  refine ⟨F, fun U x y => ?_, fun F' hF' => hu F' fun U e s => ?_⟩
  · refine ext_flat (f := .id S) (N := N)
      (F := fun V hV => ((F.app V).comp ((m.bilinear.app V).flip
        (L₁.sheaf.restrict hV y))).toAddMonoidHom)
      (G := fun V hV => ((b.app V).flip (L₁.sheaf.restrict hV y)).toAddMonoidHom) (fun h hV x => ?_)
        (fun h hV x => (b.natural h x _).symm) (fun V hV c e => ?_) x
    · exact (F.natural h _).symm.trans (congrArg (F.app _) (m.bilinear.natural h x _).symm)
    · change F.app V (m.bilinear.app V (c • L₂.flat e) _) = b.app V (c • L₂.flat e) _
      rw [m.bilinear.app_smul_left, b.app_smul_left, F.map_smul, h₁]
  · let M : L₂.fibre s ⊗[ℝ] L₁.fibre s →ₗ[ℝ] L.FlatSection (L₂.near s ⊓ L₁.near s) :=
      TensorProduct.lift (m.onFlat.compl₁₂ ((FlatSection.restrict inf_le_left).comp (L₂.extend s))
        ((FlatSection.restrict inf_le_right).comp (L₁.extend s)))
    have hM := LinearMap.congr_fun (TensorProduct.ext' (g := (FlatSection.eval
      ⟨s.1, mem_near_inf L₂ L₁ s⟩).comp M) (h := TensorProduct.lift (m.app s)) fun x y =>
        congrArg₂ (fun x y => m.app s x y) (L₂.move_self s x) (L₁.move_self s y)) (σ s (e.1 s))
    have hM' := LinearMap.congr_fun (TensorProduct.ext' (g := (F'.app _).comp (L.flat.comp M))
      (h := onTensor b s) fun x y => (congrArg (F'.app _) (m.bilinear_flat _ _).symm).trans
        (hF' _ _ _)) (σ s (e.1 s))
    have h := (eqNear_flat (e := e) (e' := M (σ s (e.1 s))) s.2 (mem_near_inf L₂ L₁ s)
      (((hσ' s _).symm).trans hM.symm)).operator F'
    exact hM' ▸ h

theorem isTensor_bilinear (h : ∀ s, IsTensorProduct (m.app s)) : m.bilinear.IsTensor := fun _ b =>
  m.existsUnique_operator_of_ker (fun s => (h s).surjective) b fun s z hz => by
    rw [(h s).injective (hz.trans (map_zero _).symm), map_zero]
    exact .refl _ (mem_near_inf L₂ L₁ s)

/-- If the fibres of `L` are the tensor products of those of `L₂` and `L₁` over those of `A`, then
the same holds for the families. -/
theorem isTensorOver_bilinear {r : Mul L₂ A L₂} {l : Mul A L₁ L₁}
    (hm : ∀ s x a y, m.app s (r.app s x a) y = m.app s x (l.app s a y))
    (hs : ∀ s, Function.Surjective (TensorProduct.lift (m.app s)))
    (hk : ∀ s, LinearMap.ker (TensorProduct.lift (m.app s)) ≤ Submodule.span ℝ
      {z | ∃ x a y, z = r.app s x a ⊗ₜ[ℝ] y - x ⊗ₜ[ℝ] l.app s a y}) :
    m.bilinear.IsTensorOver r.bilinear l.bilinear := by
  refine ⟨fun U x a y => bilinear_assoc hm x a y, fun N b hb =>
    m.existsUnique_operator_of_ker hs b fun s z hz => ?_⟩
  replace hz := hk s hz
  induction hz using Submodule.span_induction with
  | zero =>
    rw [map_zero]
    exact .refl _ (mem_near_inf L₂ L₁ s)
  | add z z' _ _ h h' =>
    have h := h.add h'
    rwa [← map_add, add_zero] at h
  | smul c z _ h =>
    have h := h.smul c
    rwa [← map_smul, smul_zero] at h
  | mem z h =>
    obtain ⟨x, a, y, rfl⟩ := h
    let O := L₂.near s ⊓ A.near s ⊓ L₁.near s
    have hO : s ∈ O := ⟨⟨L₂.mem_near s, A.mem_near s⟩, L₁.mem_near s⟩
    let x' : L₂.FlatSection O := (L₂.extend s x).restrict (inf_le_left.trans inf_le_left)
    let a' : A.FlatSection O := (A.extend s a).restrict (inf_le_left.trans inf_le_right)
    let y' : L₁.FlatSection O := (L₁.extend s y).restrict inf_le_right
    have h := hb O (L₂.flat x') (A.flat a') (L₁.flat y')
    rw [r.bilinear_flat, l.bilinear_flat] at h
    have h₁ : EqNear N s _
        (onTensor b s (r.app s (L₂.move s s x) (A.move s s a) ⊗ₜ L₁.move s s y)) :=
      eqNear_bilinear b (r.onFlat x' a') y' hO
    have h₂ : EqNear N s _
        (onTensor b s (L₂.move s s x ⊗ₜ l.app s (A.move s s a) (L₁.move s s y))) :=
      eqNear_bilinear b x' (l.onFlat a' y') hO
    rw [move_self, move_self, move_self, h] at h₁
    rw [move_self, move_self, move_self] at h₂
    have h₃ := (h₁.symm.trans h₂).add ((EqNear.refl (onTensor b s (x ⊗ₜ l.app s a y))
      (mem_near_inf L₂ L₁ s)).smul (-1))
    rwa [neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg, sub_self, ← map_sub] at h₃

end Mul

end FurtherNotions.LocalSystem

end
