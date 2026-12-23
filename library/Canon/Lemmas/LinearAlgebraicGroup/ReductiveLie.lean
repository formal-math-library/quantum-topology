/-
The Lie algebra of a reductive group is reductive and its centre consists of semisimple matrices.
-/
import Mathlib.Algebra.Lie.LieTheorem
import Mathlib.Algebra.Lie.AdjointAction.Basic
import Mathlib.Algebra.Lie.Quotient
import Mathlib.Algebra.Lie.Solvable
import Canon.Lemmas.LinearAlgebraicGroup.Adjoint
import Canon.Lemmas.LinearAlgebraicGroup.GroupClosure
import Canon.Lemmas.LinearAlgebraicGroup.JordanParts

/-!
# The Lie algebra of a reductive group

Let `G` be a reductive subgroup of `GL n ℂ` with Lie algebra `𝔤`.  A space of commuting nilpotent
matrices in `𝔤` that `G` normalises is zero, as the closure of its exponentials would be a normal
connected unipotent subgroup.  By Lie's theorem the bracket of `𝔤` with its radical consists of
nilpotent matrices, so its centre, hence the bracket itself, vanishes: the radical is the centre.
A central element has a central nilpotent Jordan part, which is zero.

## Main results

* `LinearAlgebraicGroup.isNilpotent_toEnd_of_mem_lie_top_radical`: in a finite-dimensional
  representation the bracket of a Lie algebra with its radical acts nilpotently.
* `LinearAlgebraicGroup.IsReductive.radical_eq_center`: the radical of `𝔤` is its centre.
* `LinearAlgebraicGroup.IsReductive.iSup_eigenspace_of_central`: central elements are
  diagonalisable.
-/

open scoped Matrix.Norms.L2Operator Topology

attribute [local instance] LieRing.ofAssociativeRing

noncomputable section

namespace LinearAlgebraicGroup

open LieModule in
/-- In a finite-dimensional representation of a Lie algebra over `ℂ`, every element of the bracket
of the algebra with its radical acts by a nilpotent endomorphism. -/
theorem isNilpotent_toEnd_of_mem_lie_top_radical {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    [Module.Finite ℂ L] {M : Type*} [AddCommGroup M] [Module ℂ M] [Module.Finite ℂ M]
    [LieRingModule L M] [LieModule ℂ L M] {x : L}
    (hx : x ∈ ⁅(⊤ : LieIdeal ℂ L), LieAlgebra.radical ℂ L⁆) :
    IsNilpotent (toEnd ℂ L M x) := by
  induction hd : Module.finrank ℂ M using Nat.strong_induction_on generalizing M with
  | _ d ih =>
    subst hd
    rcases subsingleton_or_nontrivial M with hM | hM
    · exact ⟨1, by ext m; exact Subsingleton.elim _ _⟩
    obtain ⟨χ, hχ⟩ := exists_nontrivial_weightSpace_of_isSolvable ℂ (LieAlgebra.radical ℂ L) M
    let W : LieSubmodule ℂ L M := weightSpaceOfIsLieTower ℂ M χ
    have hWmem : ∀ w ∈ W, ∀ r : LieAlgebra.radical ℂ L, ⁅(r : L), w⁆ = χ r • w := fun w hw r =>
      (mem_weightSpace χ w).1 hw r
    have hW : Nontrivial W := hχ
    have hzero : ∀ w ∈ W, ⁅x, w⁆ = 0 := by
      clear ih
      rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span] at hx
      induction hx using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨l, r, rfl⟩ := hy
        intro w hw
        rw [lie_lie, hWmem _ (W.lie_mem hw) r, hWmem w hw r, lie_smul, sub_self]
      | zero => exact fun w _ => zero_lie w
      | add y z _ _ hy hz => intro w hw; rw [add_lie, hy w hw, hz w hw, add_zero]
      | smul c y _ hy => intro w hw; rw [smul_lie, hy w hw, smul_zero]
    have hlt : Module.finrank ℂ (M ⧸ W) < Module.finrank ℂ M := by
      have h1 := Submodule.finrank_quotient_add_finrank W.toSubmodule
      have h2 : 0 < Module.finrank ℂ W.toSubmodule := Module.finrank_pos (M := W)
      have h3 : Module.finrank ℂ (M ⧸ W) = Module.finrank ℂ (M ⧸ W.toSubmodule) := rfl
      omega
    obtain ⟨k, hk⟩ := ih _ hlt (M := M ⧸ W) rfl
    have hcomp : ∀ (j : ℕ) (m : M),
        LieSubmodule.Quotient.mk' W ((toEnd ℂ L M x ^ j) m) =
          (toEnd ℂ L (M ⧸ W) x ^ j) (LieSubmodule.Quotient.mk' W m) := by
      intro j
      induction j with
      | zero => simp
      | succ j ihj =>
        intro m
        rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ihj,
          toEnd_apply_apply, toEnd_apply_apply, LieModuleHom.map_lie]
    refine ⟨k + 1, LinearMap.ext fun m => ?_⟩
    rw [pow_succ', Module.End.mul_apply, toEnd_apply_apply]
    refine hzero _ ((LieSubmodule.Quotient.mk_eq_zero (N := W)).1 ?_)
    rw [hcomp, hk]
    rfl

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (GL n ℂ)}

/-- The Lie algebra is finite-dimensional. -/
instance finite_lieAlgebra (G : Subgroup (GL n ℂ)) : Module.Finite ℂ (lieAlgebra G) :=
  inferInstanceAs (Module.Finite ℂ (lieAlgebra G).toSubmodule)

/-- The adjoint action of an element of `G` on the Lie algebra of `G`. -/
def adjointHom (G : Subgroup (GL n ℂ)) (g : GL n ℂ) (hg : g ∈ G) :
    lieAlgebra G →ₗ⁅ℂ⁆ lieAlgebra G where
  toFun X := ⟨(g : Matrix n n ℂ) * X * ((g⁻¹ : GL n ℂ) : Matrix n n ℂ),
    conj_mem_lieAlgebra_of_mem G hg X.2⟩
  map_add' X Y := Subtype.ext (by simp [mul_add, add_mul])
  map_smul' c X := Subtype.ext (by simp)
  map_lie' {X Y} := Subtype.ext (by
    simp only [LieSubalgebra.coe_bracket, Ring.lie_def, mul_sub, sub_mul]
    simp only [mul_assoc, Units.inv_mul_cancel_left])

/-- The adjoint action on underlying matrices. -/
@[simp]
theorem coe_adjointHom (g : GL n ℂ) (hg : g ∈ G) (X : lieAlgebra G) :
    (adjointHom G g hg X : Matrix n n ℂ) =
      (g : Matrix n n ℂ) * X * ((g⁻¹ : GL n ℂ) : Matrix n n ℂ) :=
  rfl

/-- The adjoint action of the inverse undoes the adjoint action. -/
theorem adjointHom_inv_apply (g : GL n ℂ) (hg : g ∈ G) (X : lieAlgebra G) :
    adjointHom G g⁻¹ (inv_mem hg) (adjointHom G g hg X) = X :=
  Subtype.ext (by
    simp only [coe_adjointHom, inv_inv]
    simp [mul_assoc])

/-- The adjoint action preserves the radical. -/
theorem adjointHom_mem_radical (g : GL n ℂ) (hg : g ∈ G) {X : lieAlgebra G}
    (hX : X ∈ LieAlgebra.radical ℂ (lieAlgebra G)) :
    adjointHom G g hg X ∈ LieAlgebra.radical ℂ (lieAlgebra G) := by
  set ψ := adjointHom G g⁻¹ (inv_mem hg)
  let I := LieIdeal.comap ψ (LieAlgebra.radical ℂ (lieAlgebra G))
  have hmem : ∀ y : I, ψ y ∈ LieAlgebra.radical ℂ (lieAlgebra G) := fun y => y.2
  let f : I →ₗ⁅ℂ⁆ LieAlgebra.radical ℂ (lieAlgebra G) :=
    { toFun := fun y => ⟨ψ y, hmem y⟩
      map_add' := fun y z => Subtype.ext (map_add ψ _ _)
      map_smul' := fun c y => Subtype.ext (map_smul ψ c _)
      map_lie' := fun {y z} => Subtype.ext (LieHom.map_lie ψ _ _) }
  have hf : Function.Injective f := by
    intro y z h
    have h' := congrArg Subtype.val h
    refine Subtype.ext (Subtype.ext ?_)
    have h'' := congrArg (fun u : lieAlgebra G => (g : Matrix n n ℂ) * u *
      ((g⁻¹ : GL n ℂ) : Matrix n n ℂ)) h'
    simpa [f, ψ, mul_assoc] using h''
  have hI : I ≤ LieAlgebra.radical ℂ (lieAlgebra G) :=
    (LieAlgebra.LieIdeal.solvable_iff_le_radical ℂ _ I).1 (hf.lieAlgebra_isSolvable)
  refine hI ?_
  change ψ (adjointHom G g hg X) ∈ LieAlgebra.radical ℂ (lieAlgebra G)
  rwa [adjointHom_inv_apply]

/-- The adjoint action preserves the bracket of the Lie algebra with its radical. -/
theorem adjointHom_mem_lie_top_radical (g : GL n ℂ) (hg : g ∈ G) {X : lieAlgebra G}
    (hX : X ∈ ⁅(⊤ : LieIdeal ℂ (lieAlgebra G)), LieAlgebra.radical ℂ (lieAlgebra G)⁆) :
    adjointHom G g hg X ∈
      ⁅(⊤ : LieIdeal ℂ (lieAlgebra G)), LieAlgebra.radical ℂ (lieAlgebra G)⁆ := by
  rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span] at hX ⊢
  induction hX using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨l, r, rfl⟩ := hy
    rw [LieHom.map_lie]
    exact Submodule.subset_span
      ⟨⟨adjointHom G g hg l, trivial⟩, ⟨_, adjointHom_mem_radical g hg r.2⟩, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | smul c y _ hy => rw [map_smul]; exact Submodule.smul_mem _ c hy

/-- An element of the bracket of the Lie algebra with its radical is a nilpotent matrix. -/
theorem isNilpotent_of_mem_lie_top_radical {X : lieAlgebra G}
    (hX : X ∈ ⁅(⊤ : LieIdeal ℂ (lieAlgebra G)), LieAlgebra.radical ℂ (lieAlgebra G)⁆) :
    IsNilpotent (X : Matrix n n ℂ) := by
  let φ : lieAlgebra G →ₗ⁅ℂ⁆ Module.End ℂ (n → ℂ) :=
    (Matrix.toLinAlgEquiv' (R := ℂ) (n := n)).toAlgHom.toLieHom.comp (lieAlgebra G).incl
  let _ := LieRingModule.compLieHom (n → ℂ) φ
  have : LieModule ℂ (lieAlgebra G) (n → ℂ) := LieModule.compLieHom (n → ℂ) φ
  have h := isNilpotent_toEnd_of_mem_lie_top_radical (M := n → ℂ) hX
  have e : LieModule.toEnd ℂ (lieAlgebra G) (n → ℂ) X =
      Matrix.toLinAlgEquiv' (X : Matrix n n ℂ) := rfl
  rw [e] at h
  exact (IsNilpotent.map_iff (Matrix.toLinAlgEquiv' (R := ℂ) (n := n)).injective).1 h

/-- A space of commuting nilpotent matrices in the Lie algebra of a reductive group that is
normalised by the group is zero. -/
theorem IsReductive.eq_bot_of_forall_conj (hG : IsReductive G) {a : Submodule ℂ (Matrix n n ℂ)}
    (ha : ∀ X ∈ a, ∀ Y ∈ a, Commute X Y) (hn : ∀ X ∈ a, IsNilpotent X)
    (hle : a ≤ (lieAlgebra G).toSubmodule)
    (hst : ∀ g ∈ G, ∀ X ∈ a, (g : Matrix n n ℂ) * X * ((g⁻¹ : GL n ℂ) : Matrix n n ℂ) ∈ a) :
    a = ⊥ := by
  have hN := hG.2 (zariskiClosure (expSubgroup a ha)) (zariskiClosure_expSubgroup_le hG.1 hle)
    (fun g hg u hu => conj_mem_zariskiClosure (fun v hv => by
      obtain ⟨X, hX, rfl⟩ := hv
      exact ⟨_, hst g hg X hX, expUnit_conj g X⟩) hu)
    (isClosed_zariskiClosure _) (isConnected_zariskiClosure (isConnected_expSubgroup a ha))
    (fun u hu => isNilpotent_sub_one_of_mem_zariskiClosure_expSubgroup hn hu)
  refine (Submodule.eq_bot_iff a).2 fun X hX => ?_
  have h1 : ∀ z : ℂ, NormedSpace.exp (z • X) = 1 := fun z => by
    have h := le_zariskiClosure _ (expUnit_mem_expSubgroup (ha := ha) (a.smul_mem z hX))
    rw [hN, Subgroup.mem_bot] at h
    simpa using congrArg Units.val h
  have h2 := hasDerivAt_exp_smul_const (𝕂 := ℂ) X (0 : ℂ)
  simp only [h1, one_mul] at h2
  exact h2.unique (hasDerivAt_const _ _)

/-- A nilpotent matrix of the Lie algebra of a reductive group that commutes with the Lie algebra
is zero. -/
theorem IsReductive.eq_zero_of_central_of_isNilpotent (hG : IsReductive G) {X : Matrix n n ℂ}
    (hX : X ∈ lieAlgebra G) (hc : ∀ Y ∈ lieAlgebra G, Commute X Y) (hn : IsNilpotent X) :
    X = 0 := by
  let a : Submodule ℂ (Matrix n n ℂ) :=
    { carrier := {Y | Y ∈ lieAlgebra G ∧ (∀ Z ∈ lieAlgebra G, Commute Y Z) ∧ IsNilpotent Y}
      zero_mem' := ⟨zero_mem _, fun Z _ => Commute.zero_left Z, IsNilpotent.zero⟩
      add_mem' := fun {Y Z} hY hZ => ⟨add_mem hY.1 hZ.1,
        fun W hW => (hY.2.1 W hW).add_left (hZ.2.1 W hW),
        (hY.2.1 Z hZ.1).isNilpotent_add hY.2.2 hZ.2.2⟩
      smul_mem' := fun c Y hY => ⟨(lieAlgebra G).smul_mem c hY.1,
        fun W hW => (hY.2.1 W hW).smul_left c, hY.2.2.smul c⟩ }
  have hbot : a = ⊥ := hG.eq_bot_of_forall_conj (fun Y hY Z hZ => hY.2.1 Z hZ.1)
    (fun Y hY => hY.2.2) (fun Y hY => hY.1) fun g hg Y hY => by
      refine ⟨conj_mem_lieAlgebra_of_mem G hg hY.1, fun Z hZ => ?_, ?_⟩
      · have hZ' := conj_mem_lieAlgebra_of_mem G (inv_mem hg) hZ
        rw [inv_inv] at hZ'
        change _ * _ = _ * _
        calc (g : Matrix n n ℂ) * Y * ((g⁻¹ : GL n ℂ) : Matrix n n ℂ) * Z
            = (g : Matrix n n ℂ) * (Y * (((g⁻¹ : GL n ℂ) : Matrix n n ℂ) * Z * g)) *
                ((g⁻¹ : GL n ℂ) : Matrix n n ℂ) := by simp [mul_assoc]
          _ = (g : Matrix n n ℂ) * ((((g⁻¹ : GL n ℂ) : Matrix n n ℂ) * Z * g) * Y) *
                ((g⁻¹ : GL n ℂ) : Matrix n n ℂ) := by rw [(hY.2.1 _ hZ').eq]
          _ = Z * ((g : Matrix n n ℂ) * Y * ((g⁻¹ : GL n ℂ) : Matrix n n ℂ)) := by
            simp [mul_assoc]
      · obtain ⟨k, hk⟩ := hY.2.2
        exact ⟨k, by rw [Units.conj_pow, hk, mul_zero, zero_mul]⟩
  exact (Submodule.eq_bot_iff a).1 hbot X ⟨hX, hc, hn⟩

/-- The radical of the Lie algebra of a reductive group is its centre. -/
theorem IsReductive.radical_eq_center (hG : IsReductive G) :
    LieAlgebra.radical ℂ (lieAlgebra G) = LieAlgebra.center ℂ (lieAlgebra G) := by
  set S := ⁅(⊤ : LieIdeal ℂ (lieAlgebra G)), LieAlgebra.radical ℂ (lieAlgebra G)⁆ with hS
  suffices hbot : S = ⊥ by
    refine le_antisymm (fun r hr => ?_) (LieAlgebra.center_le_radical ℂ _)
    refine (LieModule.mem_maxTrivSubmodule ℂ _ _ r).2 fun x => ?_
    have h : ⁅x, r⁆ ∈ S := LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) hr
    rwa [hbot, LieSubmodule.mem_bot] at h
  -- the part of `S` that commutes with all of `S`
  let a : Submodule ℂ (Matrix n n ℂ) := Submodule.map (lieAlgebra G).toSubmodule.subtype
    { carrier := {X : lieAlgebra G | X ∈ S ∧ ∀ Y ∈ S, ⁅X, Y⁆ = 0}
      zero_mem' := ⟨zero_mem S, fun Y _ => zero_lie Y⟩
      add_mem' := fun {X X'} hX hX' => ⟨add_mem hX.1 hX'.1,
        fun Y hY => by rw [add_lie, hX.2 Y hY, hX'.2 Y hY, add_zero]⟩
      smul_mem' := fun c X hX => ⟨S.smul_mem c hX.1,
        fun Y hY => by rw [smul_lie, hX.2 Y hY, smul_zero]⟩ }
  have hmem : ∀ Z ∈ a, ∃ X : lieAlgebra G, (X : Matrix n n ℂ) = Z ∧ X ∈ S ∧
      ∀ Y ∈ S, ⁅X, Y⁆ = 0 := by
    rintro _ ⟨X, hX, rfl⟩
    exact ⟨X, rfl, hX⟩
  have ha0 : a = ⊥ := by
    refine hG.eq_bot_of_forall_conj (fun Z hZ W hW => ?_) (fun Z hZ => ?_)
      (fun Z hZ => ?_) fun g hg Z hZ => ?_
    · obtain ⟨X, rfl, -, hc⟩ := hmem Z hZ
      obtain ⟨Y, rfl, hY, -⟩ := hmem W hW
      have h := congrArg Subtype.val (hc Y hY)
      rwa [LieSubalgebra.coe_bracket, Ring.lie_def, ZeroMemClass.coe_zero, sub_eq_zero] at h
    · obtain ⟨X, rfl, hX, -⟩ := hmem Z hZ
      exact isNilpotent_of_mem_lie_top_radical hX
    · obtain ⟨X, rfl, -, -⟩ := hmem Z hZ
      exact X.2
    · obtain ⟨X, rfl, hX, hc⟩ := hmem Z hZ
      refine ⟨adjointHom G g hg X, ⟨adjointHom_mem_lie_top_radical g hg hX, fun Y hY => ?_⟩, rfl⟩
      have h := hc _ (adjointHom_mem_lie_top_radical g⁻¹ (inv_mem hg) hY)
      have h' := congrArg (adjointHom G g hg) h
      rw [LieHom.map_lie, map_zero] at h'
      have e := adjointHom_inv_apply g⁻¹ (inv_mem hg) Y
      simp only [inv_inv] at e
      rwa [e] at h'
  refine (LieSubmodule.eq_bot_iff S).2 fun x hx => ?_
  by_contra hx0
  have hnt : Nontrivial S := ⟨⟨⟨x, hx⟩, 0, fun h => hx0 (congrArg Subtype.val h)⟩⟩
  have : LieAlgebra.IsSolvable S :=
    LieAlgebra.LieIdeal.solvable_iff_le_radical ℂ _ S |>.2 (LieSubmodule.lie_le_right _ _)
  obtain ⟨χ, hχ⟩ := LieModule.exists_nontrivial_weightSpace_of_isSolvable ℂ S S
  obtain ⟨⟨y, hy⟩, hy0⟩ := exists_ne (0 : LieModule.weightSpace S χ)
  have hy' : ∀ z : S, ⁅z, y⁆ = χ z • y := (LieModule.mem_weightSpace χ y).1 hy
  have hyne : y ≠ 0 := fun h => hy0 (Subtype.ext h)
  have hχ0 : ∀ z : S, χ z = 0 := fun z => by
    have hz := LieAlgebra.ad_nilpotent_of_nilpotent (R := ℂ)
      (isNilpotent_of_mem_lie_top_radical z.2)
    obtain ⟨k, hk⟩ := hz
    have hpow : ∀ j : ℕ, ((LieAlgebra.ad ℂ (Matrix n n ℂ) (z : lieAlgebra G)) ^ j)
        ((y : lieAlgebra G) : Matrix n n ℂ) =
          χ z ^ j • ((y : lieAlgebra G) : Matrix n n ℂ) := fun j => by
      induction j with
      | zero => simp
      | succ j ihj =>
        have h := congrArg (fun u : S => ((u : lieAlgebra G) : Matrix n n ℂ)) (hy' z)
        simp only [LieSubmodule.coe_bracket, LieIdeal.coe_bracket_of_module,
          LieSubalgebra.coe_bracket, SetLike.val_smul] at h
        rw [pow_succ', Module.End.mul_apply, ihj, map_smul, LieAlgebra.ad_apply, h, smul_smul,
          ← pow_succ]
    have h0 := hpow k
    rw [hk, LinearMap.zero_apply, eq_comm, smul_eq_zero] at h0
    refine (h0.resolve_right fun h => hyne (Subtype.ext (Subtype.ext h))) |> eq_zero_of_pow_eq_zero
  have hya : ((y : lieAlgebra G) : Matrix n n ℂ) ∈ a := by
    refine ⟨y, ⟨y.2, fun Y hY => ?_⟩, rfl⟩
    have h := congrArg Subtype.val (hy' ⟨Y, hY⟩)
    rw [hχ0, zero_smul] at h
    rw [← lie_skew, neg_eq_zero]
    exact h
  rw [ha0, Submodule.mem_bot] at hya
  exact hyne (Subtype.ext (Subtype.ext hya))

/-- An element of the Lie algebra of a reductive group that commutes with the Lie algebra is a
diagonalisable matrix. -/
theorem IsReductive.iSup_eigenspace_of_central (hG : IsReductive G) {X : Matrix n n ℂ}
    (hX : X ∈ lieAlgebra G) (hc : ∀ Y ∈ lieAlgebra G, Commute X Y) :
    ⨆ μ, Module.End.eigenspace (Matrix.toLin' X) μ = ⊤ := by
  obtain ⟨s, N, -, hN, rfl, hs, hnil, -, hcomm⟩ := exists_jordan_parts hG.1 hX
  rw [hG.eq_zero_of_central_of_isNilpotent hN
    (fun Y hY => ((hcomm Y (hc Y hY).symm).2).symm) hnil, add_zero]
  exact hs

end LinearAlgebraicGroup
