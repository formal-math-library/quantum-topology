import Canon.Lemmas.Lie.CartanConjugacy
import Canon.Lemmas.Lie.ClassicalRMatrix.Frame
import Canon.Lemmas.Lie.StandardParabolic
import Canon.Lemmas.Lie.WeylLift

/-!
# Standard position of the operator of a classical r-matrix

For a Cartan subalgebra `H` and a base of its roots, an operator is in standard position when it
preserves `H` and the sums of the root spaces of the positive and of the negative roots, is
unipotent on the first and nilpotent on the second. The operator of a classical r-matrix is
carried into standard position by an automorphism: the intersection of an invariant pair of Borel
subalgebras is carried to `H` and its nilradical to the positive one by reflections.

## Main results

* `LieAlgebra.BelavinDrinfeld.IsCayley.exists_isStandard`: standard position up to automorphisms.
-/

noncomputable section

open Module Module.End LieModule

namespace LieAlgebra

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  [IsKilling K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]

open IsKilling in
/-- The sum of the root spaces of the positive roots of a base. -/
def posRootSpan (base : (rootSystem H).Base) : Submodule K L :=
  ⨆ β : {β : H.root // base.IsPos β}, (rootSpace H β.1.1).toSubmodule

open IsKilling in
/-- The sum of the root spaces of the negative roots of a base. -/
def negRootSpan (base : (rootSystem H).Base) : Submodule K L :=
  ⨆ β : {β : H.root // ¬ base.IsPos β}, (rootSpace H β.1.1).toSubmodule

open IsKilling in
theorem rootSpace_le_posRootSpan {base : (rootSystem H).Base} {β : H.root} (h : base.IsPos β) :
    (rootSpace H β.1).toSubmodule ≤ posRootSpan base :=
  le_iSup (fun β : {β : H.root // base.IsPos β} ↦ (rootSpace H β.1.1).toSubmodule) ⟨β, h⟩

open IsKilling in
theorem rootSpace_le_negRootSpan {base : (rootSystem H).Base} {β : H.root}
    (h : ¬ base.IsPos β) : (rootSpace H β.1).toSubmodule ≤ negRootSpan base :=
  le_iSup (fun β : {β : H.root // ¬ base.IsPos β} ↦ (rootSpace H β.1.1).toSubmodule) ⟨β, h⟩

open IsKilling in
/-- `L` is the sum of the positive root spaces, `H` and the negative root spaces. -/
theorem exists_triangular_decomposition (base : (rootSystem H).Base) (x : L) :
    ∃ p ∈ posRootSpan base, ∃ k ∈ H, ∃ m ∈ negRootSpan base, p + k + m = x := by
  have hx : x ∈ ⨆ χ : Weight K H L, (rootSpace H χ).toSubmodule := by
    rw [← LieSubmodule.iSup_toSubmodule, iSup_genWeightSpace_eq_top']; trivial
  induction hx using Submodule.iSup_induction' with
  | zero => exact ⟨0, zero_mem _, 0, zero_mem _, 0, zero_mem _, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨p, hp, k, hk, m, hm, rfl⟩ := hy
    obtain ⟨p', hp', k', hk', m', hm', rfl⟩ := hz
    exact ⟨p + p', add_mem hp hp', k + k', add_mem hk hk', m + m', add_mem hm hm', by abel⟩
  | mem χ y hy =>
    by_cases hχ : χ.IsZero
    · rw [LieSubmodule.mem_toSubmodule, show (χ : H → K) = 0 from hχ] at hy
      exact ⟨0, zero_mem _, y, (rootSpace_zero_eq K L H).le hy, 0, zero_mem _, by simp⟩
    · let β : H.root := ⟨χ, by simpa [LieSubalgebra.root] using hχ⟩
      by_cases hβ : base.IsPos β
      · exact ⟨y, rootSpace_le_posRootSpan hβ hy, 0, zero_mem _, 0, zero_mem _, by simp⟩
      · exact ⟨0, zero_mem _, 0, zero_mem _, y, rootSpace_le_negRootSpan hβ hy, by simp⟩

namespace BelavinDrinfeld

open IsKilling in
/-- The standard position of an operator for a Cartan subalgebra and a base of its roots. -/
structure IsStandard (base : (rootSystem H).Base) (f : Module.End K L) : Prop where
  map_cartan : ∀ x ∈ H, f x ∈ H
  map_pos : ∀ x ∈ posRootSpan base, f x ∈ posRootSpan base
  map_neg : ∀ x ∈ negRootSpan base, f x ∈ negRootSpan base
  pos_le : posRootSpan base ≤ f.maxGenEigenspace 1
  neg_le : negRootSpan base ≤ f.maxGenEigenspace 0

omit [CharZero K] [FiniteDimensional K L] [IsKilling K L] in
/-- Conjugating by an automorphism keeps the Cayley equations for the Killing form. -/
theorem IsCayley.conj {f : Module.End K L} (hf : IsCayley (killingForm K L) f)
    (φ : L ≃ₗ⁅K⁆ L) : IsCayley (killingForm K L) (φ.toLinearEquiv.conj f) where
  lie_map x y := by
    have h := congrArg φ (hf.lie_map (φ.symm x) (φ.symm y))
    rw [LieEquiv.map_lie] at h
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
    refine h.trans ?_
    change φ (f _) = φ (f (φ.symm _))
    simp only [map_add, map_sub, LieEquiv.map_lie,
      show ∀ a, φ.toLinearEquiv.symm a = φ.symm a from fun _ ↦ rfl,
      show ∀ a, φ.toLinearEquiv a = φ a from fun _ ↦ rfl, LieEquiv.symm_apply_apply]
  form_map x y := by
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
    change killingForm K L (φ (f (φ.symm x))) y + killingForm K L x (φ (f (φ.symm y))) = _
    have h := hf.form_map (φ.symm x) (φ.symm y)
    rw [← killingForm_of_equiv_apply φ (f (φ.symm x)), ← killingForm_of_equiv_apply φ (φ.symm x),
      φ.apply_symm_apply, φ.apply_symm_apply, killingForm_of_equiv_apply φ.symm] at h
    exact h

end BelavinDrinfeld

open BelavinDrinfeld

/-- An operator respects a pair of subalgebras: it preserves their orthogonals and their
intersection, and is unipotent on the first orthogonal and nilpotent on the second. -/
structure IsFramed (f : Module.End K L) (b b' : LieSubalgebra K L) : Prop where
  orth_le : killingOrth b ≤ f.maxGenEigenspace 1
  orth_le' : killingOrth b' ≤ f.maxGenEigenspace 0
  map_orth : ∀ x ∈ killingOrth b, f x ∈ killingOrth b
  map_orth' : ∀ x ∈ killingOrth b', f x ∈ killingOrth b'
  map_inf : ∀ x ∈ b ⊓ b', f x ∈ b ⊓ b'

omit [IsKilling K L] [CharZero K] [FiniteDimensional K L] in
theorem killingOrth_map (φ : L ≃ₗ⁅K⁆ L) (b : LieSubalgebra K L) :
    killingOrth (b.map φ.toLieHom) = (killingOrth b).map (φ.toLinearEquiv : L →ₗ[K] L) := by
  ext x
  rw [mem_killingOrth, Submodule.mem_map_equiv, mem_killingOrth]
  constructor
  · intro h y hy
    have := h (φ y) ⟨y, hy, rfl⟩
    rwa [← φ.apply_symm_apply x, killingForm_of_equiv_apply] at this
  · rintro h _ ⟨y, hy, rfl⟩
    change killingForm K L (φ y) x = 0
    rw [← φ.apply_symm_apply x, killingForm_of_equiv_apply]
    exact h y hy

omit [IsKilling K L] [CharZero K] [FiniteDimensional K L] in
theorem mem_map_equiv {φ : L ≃ₗ⁅K⁆ L} {S : LieSubalgebra K L} {x : L} :
    x ∈ S.map φ.toLieHom ↔ φ.symm x ∈ S :=
  ⟨fun ⟨y, hy, hyx⟩ ↦ by rw [← hyx]; simpa using hy,
    fun h ↦ ⟨φ.symm x, h, φ.apply_symm_apply x⟩⟩

omit [IsKilling K L] [CharZero K] [FiniteDimensional K L] in
theorem isSolvable_map (φ : L ≃ₗ⁅K⁆ L) {S : LieSubalgebra K L} [IsSolvable S] :
    IsSolvable (S.map φ.toLieHom) :=
  (solvable_iff_equiv_solvable (φ.ofSubalgebras S (S.map φ.toLieHom) rfl).symm).mpr ‹_›

omit [IsKilling K L] [CharZero K] [FiniteDimensional K L] in
theorem maximal_map (φ : L ≃ₗ⁅K⁆ L) {b : LieSubalgebra K L}
    (h : Maximal (fun S : LieSubalgebra K L ↦ IsSolvable S) b) :
    Maximal (fun S : LieSubalgebra K L ↦ IsSolvable S) (b.map φ.toLieHom) := by
  have := h.prop
  refine ⟨isSolvable_map φ, fun S hS hle x hx ↦ ?_⟩
  have : IsSolvable S := hS
  have hle' : b ≤ S.map φ.symm.toLieHom := fun y hy ↦
    ⟨φ y, hle ⟨y, hy, rfl⟩, φ.symm_apply_apply y⟩
  rw [mem_map_equiv]
  exact h.le_of_ge (isSolvable_map φ.symm) hle' ⟨x, hx, rfl⟩

omit [IsKilling K L] [CharZero K] [FiniteDimensional K L] in
theorem OppositePair.map {b b' : LieSubalgebra K L} (h : OppositePair b b') (φ : L ≃ₗ⁅K⁆ L) :
    OppositePair (b.map φ.toLieHom) (b'.map φ.toLieHom) where
  maximal := maximal_map φ h.maximal
  maximal' := maximal_map φ h.maximal'
  orth_le := (killingOrth_map φ b).le.trans (Submodule.map_mono h.orth_le)
  orth_le' := (killingOrth_map φ b').le.trans (Submodule.map_mono h.orth_le')
  span := by
    change b.toSubmodule.map (φ.toLinearEquiv : L →ₗ[K] L) ⊔
      b'.toSubmodule.map (φ.toLinearEquiv : L →ₗ[K] L) = ⊤
    rw [← Submodule.map_sup, h.span, Submodule.map_top, LinearEquiv.range]

omit [IsKilling K L] [CharZero K] [FiniteDimensional K L] in
theorem IsFramed.map {f : Module.End K L} {b b' : LieSubalgebra K L} (h : IsFramed f b b')
    (φ : L ≃ₗ⁅K⁆ L) :
    IsFramed (φ.toLinearEquiv.conj f) (b.map φ.toLieHom) (b'.map φ.toLieHom) := by
  have hconj : ∀ z, φ.toLinearEquiv.conj f (φ z) = φ (f z) := fun z ↦ by
    change φ (f (φ.symm (φ z))) = _
    rw [φ.symm_apply_apply]
  have heig : ∀ (a : K), ∀ z ∈ f.maxGenEigenspace a,
      φ z ∈ (φ.toLinearEquiv.conj f).maxGenEigenspace a := by
    intro a z hz
    obtain ⟨k, hk⟩ := (mem_maxGenEigenspace f a z).mp hz
    refine (mem_maxGenEigenspace _ a _).mpr ⟨k, ?_⟩
    suffices ∀ k, (((φ.toLinearEquiv.conj f - a • (1 : Module.End K L)) ^ k : Module.End K L))
        (φ z) = φ (((f - a • (1 : Module.End K L)) ^ k : Module.End K L) z) by
      rw [this, hk, map_zero]
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih,
        LinearMap.sub_apply, LinearMap.sub_apply, hconj, LinearMap.smul_apply,
        LinearMap.smul_apply, map_sub, map_smul]
      rfl
  constructor
  · rw [killingOrth_map]; rintro _ ⟨z, hz, rfl⟩; exact heig 1 z (h.orth_le hz)
  · rw [killingOrth_map]; rintro _ ⟨z, hz, rfl⟩; exact heig 0 z (h.orth_le' hz)
  · rw [killingOrth_map]; rintro _ ⟨z, hz, rfl⟩
    exact ⟨f z, h.map_orth z hz, (hconj z).symm⟩
  · rw [killingOrth_map]; rintro _ ⟨z, hz, rfl⟩
    exact ⟨f z, h.map_orth' z hz, (hconj z).symm⟩
  · rintro _ ⟨⟨z, hz, rfl⟩, hz'⟩
    have hz'' : z ∈ b' := by simpa using mem_map_equiv.mp hz'
    exact ⟨⟨f z, (h.map_inf z ⟨hz, hz''⟩).1, (hconj z).symm⟩,
      ⟨f z, (h.map_inf z ⟨hz, hz''⟩).2, (hconj z).symm⟩⟩

namespace OppositePair

open IsKilling

variable [IsAlgClosed K] {b b' : LieSubalgebra K L}

/-- A root space of the common Cartan subalgebra lies in one of the nilradicals. -/
theorem rootSpace_le_or (h : OppositePair b b') (hH : b ⊓ b' = H) (β : H.root) :
    (rootSpace H β.1).toSubmodule ≤ killingOrth b ∨
      (rootSpace H β.1).toSubmodule ≤ killingOrth b' := by
  have hβ : β.1.IsNonZero := (Finset.mem_filter.1 β.2).2
  obtain ⟨x, hx, hx0⟩ := β.1.exists_ne_zero
  obtain ⟨p, hp, k, hk, m, hm, rfl⟩ : ∃ p ∈ killingOrth b, ∃ k ∈ b.toSubmodule ⊓ b'.toSubmodule,
      ∃ m ∈ killingOrth b', p + k + m = x := by
    have := h.sup_eq_top ▸ Submodule.mem_top (x := x)
    obtain ⟨pk, hpk, m, hm, rfl⟩ := Submodule.mem_sup.mp this
    obtain ⟨p, hp, k, hk, rfl⟩ := Submodule.mem_sup.mp hpk
    exact ⟨p, hp, k, hk, m, hm, rfl⟩
  have hkH : k ∈ H := hH ▸ (show k ∈ b ⊓ b' from hk)
  -- each component is a weight vector
  have hcomp : ∀ t : H, ⁅(t : L), p⁆ = β.1 t • p ∧ ⁅(t : L), m⁆ = β.1 t • m ∧ β.1 t • k = 0 := by
    intro t
    have ht : (t : L) ∈ b ⊓ b' := hH.symm ▸ t.2
    have h1 : ⁅(t : L), p + k + m⁆ = β.1 t • (p + k + m) := lie_eq_smul_of_mem_rootSpace hx t
    rw [lie_add, lie_add, h.lie_eq_zero ht hk, add_zero, smul_add, smul_add] at h1
    have hp' : ⁅(t : L), p⁆ - β.1 t • p ∈ killingOrth b :=
      sub_mem (lie_mem_killingOrth ht.1 hp) (Submodule.smul_mem _ _ hp)
    have hm' : ⁅(t : L), m⁆ - β.1 t • m ∈ killingOrth b' :=
      sub_mem (lie_mem_killingOrth ht.2 hm) (Submodule.smul_mem _ _ hm)
    have h2 : ⁅(t : L), p⁆ - β.1 t • p = β.1 t • k - (⁅(t : L), m⁆ - β.1 t • m) := by
      linear_combination (norm := module) h1
    have h3 : ⁅(t : L), p⁆ - β.1 t • p = 0 := by
      refine h.eq_zero_of_mem_orth_of_mem hp' ?_
      rw [h2]
      exact sub_mem (b'.smul_mem _ hk.2) (h.orth_le' hm')
    rw [h3] at h2
    have h4 : ⁅(t : L), m⁆ - β.1 t • m = 0 := by
      refine h.symm.eq_zero_of_mem_orth_of_mem hm' ?_
      rw [← sub_eq_zero.mp h2.symm]
      exact b.smul_mem _ hk.1
    rw [h4, sub_zero] at h2
    exact ⟨sub_eq_zero.mp h3, sub_eq_zero.mp h4, h2.symm⟩
  have hk0 : k = 0 := by
    by_contra hk0
    exact hβ (funext fun t ↦ ((smul_eq_zero.mp (hcomp t).2.2).resolve_right hk0))
  subst hk0
  have mem_root : ∀ v : L, (∀ t : H, ⁅(t : L), v⁆ = β.1 t • v) → v ∈ rootSpace H β.1 :=
    fun v hv ↦ weightSpace_le_genWeightSpace L _ ((mem_weightSpace _ v).mpr hv)
  have hgen : ∀ v ∈ rootSpace H β.1, v ≠ 0 → ∀ W : Submodule K L, v ∈ W →
      (rootSpace H β.1).toSubmodule ≤ W := by
    intro v hv hv0 W hW y hy
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨v, hv⟩ : rootSpace H β.1)
      (fun e ↦ hv0 (congrArg Subtype.val e))).mp (finrank_rootSpace_eq_one β.1 hβ) ⟨y, hy⟩
    rw [show y = c • v from (congrArg Subtype.val hc).symm]
    exact W.smul_mem c hW
  by_cases hp0 : p = 0
  · refine Or.inr (hgen _ hx hx0 _ ?_)
    simpa [hp0] using hm
  · exact Or.inl (hgen p (mem_root p fun t ↦ (hcomp t).1) hp0 _ hp)

omit [CharZero K] [IsAlgClosed K] in
/-- A nilradical holds no pair of opposite roots. -/
theorem not_le_neg (h : OppositePair b b') {α β : H.root} (hαβ : (α.1 : H → K) = -β.1)
    (hβ : (rootSpace H β.1).toSubmodule ≤ killingOrth b) :
    ¬ (rootSpace H α.1).toSubmodule ≤ killingOrth b := by
  intro hα
  obtain ⟨x, hx, hx0⟩ := β.1.exists_ne_zero
  refine hx0 ((IsKilling.killingForm_nondegenerate K L).1 x fun y ↦ ?_)
  have hy : y ∈ ⨆ χ : Weight K H L, (rootSpace H χ).toSubmodule := by
    rw [← LieSubmodule.iSup_toSubmodule, iSup_genWeightSpace_eq_top']; trivial
  induction hy using Submodule.iSup_induction' with
  | zero => simp
  | add u v _ _ hu hv => simp [hu, hv]
  | mem χ u hu =>
    by_cases hχ : (β.1 : H → K) + χ = 0
    · have he : (χ : H → K) = α.1 := by rw [hαβ]; exact eq_neg_of_add_eq_zero_right hχ
      rw [LieSubmodule.mem_toSubmodule, he] at hu
      exact hα hu x (h.orth_le (hβ hx))
    · exact killingForm_apply_eq_zero_of_mem_rootSpace_of_add_ne_zero K L H hx hu hχ

/-- A root is in the first nilradical exactly when its opposite is not. -/
theorem le_iff_not_le (h : OppositePair b b') (hH : b ⊓ b' = H) {α β : H.root}
    (hαβ : (α.1 : H → K) = -β.1) :
    (rootSpace H α.1).toSubmodule ≤ killingOrth b ↔
      ¬ (rootSpace H β.1).toSubmodule ≤ killingOrth b := by
  refine ⟨fun hα hβ ↦ h.not_le_neg hαβ hβ hα, fun hβ ↦ ?_⟩
  refine (h.rootSpace_le_or hH α).resolve_right fun hα ↦ hβ ?_
  exact (h.rootSpace_le_or hH β).resolve_right fun hβ' ↦ h.symm.not_le_neg hαβ hβ' hα

variable {base : (rootSystem H).Base}

theorem posRootSpan_eq (h : OppositePair b b') (hH : b ⊓ b' = H)
    (hpos : ∀ β : H.root, base.IsPos β → (rootSpace H β.1).toSubmodule ≤ killingOrth b) :
    posRootSpan base = killingOrth b ∧ negRootSpan base = killingOrth b' := by
  let := (rootSystem H).indexNeg
  have hneg : ∀ β : H.root, ¬ base.IsPos β →
      (rootSpace H β.1).toSubmodule ≤ killingOrth b' := by
    intro β hβ
    have hn : base.IsPos (-β) := (RootPairing.Base.IsPos.neg_iff_not base β).mpr hβ
    have hroot : ((-β : H.root).1 : H → K) = -β.1 := by
      funext t
      exact LinearMap.congr_fun (show (rootSystem H).root (-β) = -(rootSystem H).root β by
        rw [RootPairing.indexNeg_neg, RootPairing.root_reflectionPerm,
          RootPairing.reflection_apply_self]) t
    exact (h.rootSpace_le_or hH β).resolve_left fun hβ' ↦ h.not_le_neg hroot hβ' (hpos _ hn)
  have hp : posRootSpan base ≤ killingOrth b := iSup_le fun β ↦ hpos _ β.2
  have hm : negRootSpan base ≤ killingOrth b' := iSup_le fun β ↦ hneg _ β.2
  refine ⟨le_antisymm hp fun x hx ↦ ?_, le_antisymm hm fun x hx ↦ ?_⟩
  · obtain ⟨p, hp', k, hk, m, hm', rfl⟩ := exists_triangular_decomposition base x
    have h0 : k + m = 0 := by
      refine h.eq_zero_of_mem_orth_of_mem ?_ (add_mem ((hH.ge hk).2) (h.orth_le' (hm hm')))
      have := sub_mem hx (hp hp')
      rwa [show p + k + m - p = k + m by abel] at this
    rwa [add_assoc, h0, add_zero]
  · obtain ⟨p, hp', k, hk, m, hm', rfl⟩ := exists_triangular_decomposition base x
    have h0 : p + k = 0 := by
      refine h.symm.eq_zero_of_mem_orth_of_mem ?_ (add_mem (h.orth_le (hp hp')) ((hH.ge hk).1))
      have := sub_mem hx (hm hm')
      rwa [add_sub_cancel_right] at this
    rwa [h0, zero_add]

omit [IsAlgClosed K] in
/-- If all simple roots are in the first nilradical then so are all positive roots. -/
theorem le_of_forall_support (h : OppositePair b b')
    (hs : ∀ α ∈ base.support, (rootSpace H α.1).toSubmodule ≤ killingOrth b) {β : H.root}
    (hβ : base.IsPos β) : (rootSpace H β.1).toSubmodule ≤ killingOrth b := by
  refine hβ.induction_on_add hs fun i j k hk hi hj ↦ ?_
  intro z hz
  have hγ : (k.1 : H → K) = i.1 + j.1 := by
    funext t
    simpa using LinearMap.congr_fun hk t
  obtain ⟨x, hx, y, hy, hxy⟩ := exists_lie_ne_zero_of_add
    (α := i.1) (β := j.1) (γ := k.1) (Finset.mem_filter.1 i.2).2 hγ
  have hmem : ⁅x, y⁆ ∈ rootSpace H k.1 := by
    rw [hγ]; exact lie_mem_genWeightSpace_of_mem_genWeightSpace hx hy
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨⁅x, y⁆, hmem⟩ : rootSpace H k.1)
      (fun e ↦ hxy (congrArg Subtype.val e))).mp
      (finrank_rootSpace_eq_one k.1 (Finset.mem_filter.1 k.2).2) ⟨z, hz⟩
  rw [show z = c • ⁅x, y⁆ from (congrArg Subtype.val hc).symm]
  exact Submodule.smul_mem _ c (lie_mem_killingOrth (h.orth_le (hi hx)) (hs j hj hy))

end OppositePair

namespace BelavinDrinfeld.IsCayley

open IsKilling

variable [IsAlgClosed K]

/-- A framed operator is moved into standard position by reflections. -/
theorem exists_isStandard_of_framed (base : (rootSystem H).Base) {f : Module.End K L}
    {b b' : LieSubalgebra K L} (h : OppositePair b b') (hf : IsFramed f b b')
    (hH : b ⊓ b' = H) :
    ∃ φ : L ≃ₗ⁅K⁆ L, IsStandard base (φ.toLinearEquiv.conj f) := by
  classical
  induction hn : (Finset.univ.filter fun β : H.root ↦
      base.IsPos β ∧ ¬ (rootSpace H β.1).toSubmodule ≤ killingOrth b).card
    using Nat.strong_induction_on generalizing f b b' with
  | _ n ih =>
    subst hn
    by_cases hs : ∀ α ∈ base.support, (rootSpace H α.1).toSubmodule ≤ killingOrth b
    · obtain ⟨hp, hm⟩ := h.posRootSpan_eq hH fun β hβ ↦ h.le_of_forall_support hs hβ
      refine ⟨LieEquiv.refl, ?_⟩
      have hrefl : (LieEquiv.refl : L ≃ₗ⁅K⁆ L).toLinearEquiv.conj f = f := by
        ext z; rfl
      rw [hrefl]
      exact ⟨fun x hx ↦ hH.le (hf.map_inf x (hH.ge hx)),
        fun x hx ↦ hp.ge (hf.map_orth x (hp.le hx)), fun x hx ↦ hm.ge (hf.map_orth' x (hm.le hx)),
        hp.le.trans hf.orth_le, hm.le.trans hf.orth_le'⟩
    push Not at hs
    obtain ⟨α, hαs, hα⟩ := hs
    obtain ⟨w, hwH, hwroot⟩ := exists_lieEquiv_reflection α
    have hwH' : (b.map w.toLieHom) ⊓ (b'.map w.toLieHom) = H := by
      have hmem : ∀ x ∈ H, w x ∈ H := fun x hx ↦ by
        rw [hwH ⟨x, hx⟩]
        exact sub_mem hx (H.smul_mem _ (SetLike.coe_mem _))
      ext x
      rw [LieSubalgebra.mem_inf, mem_map_equiv, mem_map_equiv, ← LieSubalgebra.mem_inf, hH]
      refine ⟨fun hx ↦ by simpa using hmem _ hx, fun hx ↦ ?_⟩
      let s : H := ⟨x, hx⟩ - α.1 ⟨x, hx⟩ • coroot α.1
      have hs : w (s : L) = x := by
        rw [hwH, show α.1 s = -α.1 ⟨x, hx⟩ by
          simp [s, root_apply_coroot (Finset.mem_filter.1 α.2).2]; ring]
        simp [s]
      rw [← hs, w.symm_apply_apply]
      exact s.2
    -- the reflection permutes the roots in the new nilradical
    have himage : ∀ β : H.root, (rootSpace H β.1).toSubmodule ≤ killingOrth b →
        (rootSpace H ((rootSystem H).reflectionPerm α β).1).toSubmodule ≤
          killingOrth (b.map w.toLieHom) := by
      intro β hβ y hy
      obtain ⟨x, hx, hx0⟩ := β.1.exists_ne_zero
      obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero'
        (⟨w x, hwroot β x hx⟩ : rootSpace H ((rootSystem H).reflectionPerm α β).1)
        (fun e ↦ hx0 (w.toLinearEquiv.map_eq_zero_iff.mp (congrArg Subtype.val e)))).mp
        (finrank_rootSpace_eq_one _ (Finset.mem_filter.1 ((rootSystem H).reflectionPerm α β).2).2)
        ⟨y, hy⟩
      rw [show y = c • w x from (congrArg Subtype.val hc).symm, killingOrth_map]
      exact Submodule.smul_mem _ c ⟨x, hβ hx, rfl⟩
    -- one positive root fewer is missing
    have hlt : (Finset.univ.filter fun β : H.root ↦ base.IsPos β ∧
        ¬ (rootSpace H β.1).toSubmodule ≤ killingOrth (b.map w.toLieHom)).card <
        (Finset.univ.filter fun β : H.root ↦
          base.IsPos β ∧ ¬ (rootSpace H β.1).toSubmodule ≤ killingOrth b).card := by
      have hinv : ∀ β, (rootSystem H).reflectionPerm α ((rootSystem H).reflectionPerm α β) = β :=
        fun β ↦ by simp
      refine lt_of_le_of_lt (Finset.card_le_card_of_injOn ((rootSystem H).reflectionPerm α)
        (t := (Finset.univ.filter fun β : H.root ↦ base.IsPos β ∧
          ¬ (rootSpace H β.1).toSubmodule ≤ killingOrth b).erase α) (fun β hβ ↦ ?_)
        ((rootSystem H).reflectionPerm α).injective.injOn)
        (Finset.card_erase_lt_of_mem (by simp [hα, RootPairing.Base.isPos_of_mem_support hαs]))
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hβ
      let := (rootSystem H).indexNeg
      have hαα : ((-α : H.root).1 : H → K) = -α.1 := by
        funext t
        exact LinearMap.congr_fun (show (rootSystem H).root (-α) = -(rootSystem H).root α by
          rw [RootPairing.indexNeg_neg, RootPairing.root_reflectionPerm,
            RootPairing.reflection_apply_self]) t
      have hne : β ≠ α := by
        rintro rfl
        have h1 := himage _ ((h.le_iff_not_le hH hαα).mpr hα)
        rw [show (rootSystem H).reflectionPerm β (-β) = β by simp] at h1
        exact hβ.2 h1
      have hpos : base.IsPos ((rootSystem H).reflectionPerm α β) := hβ.1.reflectionPerm hαs hne
      simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun e ↦ ?_, hpos, fun hle ↦ hβ.2 ?_⟩
      · have h1 : β = -α := by
          have := congrArg ((rootSystem H).reflectionPerm α) e
          rw [hinv] at this
          simpa using this
        rw [h1, RootPairing.Base.IsPos.neg_iff_not] at hβ
        exact hβ.1 (RootPairing.Base.isPos_of_mem_support hαs)
      · have := himage _ hle
        rwa [hinv] at this
    obtain ⟨φ, hφ⟩ := ih _ hlt (h.map w) (hf.map w) hwH' rfl
    refine ⟨w.trans φ, ?_⟩
    have : (w.trans φ).toLinearEquiv.conj f =
        φ.toLinearEquiv.conj (w.toLinearEquiv.conj f) := by
      ext z; rfl
    rwa [this]

end BelavinDrinfeld.IsCayley

open IsKilling in
/-- The operator of a classical r-matrix is in standard position after an automorphism. -/
theorem BelavinDrinfeld.IsCayley.exists_isStandard {g : Type*} [LieRing g] [LieAlgebra ℂ g]
    [FiniteDimensional ℂ g] [IsKilling ℂ g] {H : LieSubalgebra ℂ g} [H.IsCartanSubalgebra]
    (base : (rootSystem H).Base) {f : Module.End ℂ g} (hf : IsCayley (killingForm ℂ g) f) :
    ∃ φ : g ≃ₗ⁅ℂ⁆ g, IsStandard base (φ.toLinearEquiv.conj f) := by
  obtain ⟨b, b', h, h1, h2, h3, h4, h5⟩ := hf.exists_frame
  have := h.isCartanSubalgebra
  obtain ⟨ψ, hψ⟩ := exists_lieEquiv_map_cartan_eq H (b ⊓ b')
  have hH : (b.map ψ.toLieHom) ⊓ (b'.map ψ.toLieHom) = H := by
    rw [← hψ]
    ext x
    rw [LieSubalgebra.mem_inf, mem_map_equiv, mem_map_equiv, mem_map_equiv,
      LieSubalgebra.mem_inf]
  obtain ⟨φ, hφ⟩ := exists_isStandard_of_framed base (h.map ψ)
    ((⟨h1, h2, h3, h4, h5⟩ : IsFramed f b b').map ψ) hH
  refine ⟨ψ.trans φ, ?_⟩
  have : (ψ.trans φ).toLinearEquiv.conj f = φ.toLinearEquiv.conj (ψ.toLinearEquiv.conj f) := by
    ext z; rfl
  rwa [this]

end LieAlgebra
