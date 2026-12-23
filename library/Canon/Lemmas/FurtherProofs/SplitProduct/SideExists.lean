/-
A chain map on one of two diagrams side by side, extended to the whole.
-/
import Canon.Lemmas.FurtherProofs.SplitProduct.SideMap

/-!
# Chain maps tensored with the identity

The joins give every chain of diagrams side by side, in every degree from homogeneous ones, so a
chain map of the right diagram extends to the whole as the identity tensored with it.

* `FurtherProofs.SplitProduct.join_induction`, `part_induction`: joins generate.
* `FurtherProofs.SplitProduct.Beside.exists_rightChainMap`: **the extension.**
* `FurtherProofs.SplitProduct.Beside.homologyMap_rightChainMap`: it acts on one factor of the
  split product.
-/

namespace FurtherProofs.SplitProduct

open GlFoam FoamCat
open scoped TensorProduct DirectSum

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {Γ Δ Θ : PlaneWeb} (V : WebUnion Γ Δ Θ) (hΓ : HasIntegralSplitting N Γ)
  (hΔ : HasIntegralSplitting N Δ)

/-- **Joins generate the state space of a split web.** -/
theorem join_induction {P : StateSpace N ℤ Θ → Prop} (zero : P 0)
    (add : ∀ z z', P z → P z' → P (z + z')) (mk : ∀ x y, P (joinMap V hΓ hΔ x y))
    (z : StateSpace N ℤ Θ) : P z := by
  obtain ⟨w, rfl⟩ := (bijective_joinMap V hΓ hΔ).2 z
  induction w using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact zero
  | tmul x y => exact mk x y
  | add w w' hw hw' => rw [map_add]; exact add _ _ hw hw'

/-- Independent submodules are equal to smaller ones that span all. -/
theorem eq_of_le_of_iSupIndep {ι R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {p q : ι → Submodule R M} (hp : iSupIndep p) (hle : ∀ i, q i ≤ p i) (htop : ⨆ i, q i = ⊤)
    (i : ι) : q i = p i := by
  refine le_antisymm (hle i) fun x hx => ?_
  have h : x ∈ q i ⊔ ⨆ (j) (_ : j ≠ i), q j := by
    refine (?_ : ⊤ ≤ q i ⊔ ⨆ (j) (_ : j ≠ i), q j) Submodule.mem_top
    rw [← htop, iSup_split_single q i]
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 h
  have hb' : b ∈ ⨆ (j) (_ : j ≠ i), p j := iSup₂_mono (fun j _ => hle j) hb
  have : b = 0 :=
    Submodule.disjoint_def.1 (hp i) b ((Submodule.add_mem_iff_right _ (hle i ha)).1 hx) hb'
  rwa [this, add_zero]

/-- **Homogeneous joins generate each degree.** -/
theorem part_induction {J : ℤ} {P : StateSpace N ℤ Θ → Prop} (zero : P 0)
    (add : ∀ z z', P z → P z' → P (z + z')) (neg : ∀ z, P z → P (-z))
    (mk : ∀ A B x y, A + B = J → x ∈ StateSpace.part N ℤ Γ A → y ∈ StateSpace.part N ℤ Δ B →
      P (joinMap V hΓ hΔ x y)) {z : StateSpace N ℤ Θ} (hz : z ∈ StateSpace.part N ℤ Θ J) :
    P z := by
  let S : ℤ → Submodule ℤ (StateSpace N ℤ Θ) := fun J => Submodule.span ℤ
    {z | ∃ A B x y, A + B = J ∧ x ∈ StateSpace.part N ℤ Γ A ∧ y ∈ StateSpace.part N ℤ Δ B ∧
      joinMap V hΓ hΔ x y = z}
  have hle : ∀ J, S J ≤ StateSpace.part N ℤ Θ J := fun J => Submodule.span_le.2 <| by
    rintro _ ⟨A, B, x, y, rfl, hx, hy, rfl⟩
    exact joinMap_mem_part V hΓ hΔ hx hy
  have htop : ⨆ J, S J = ⊤ := by
    rw [eq_top_iff]
    rintro z -
    induction z using join_induction V hΓ hΔ with
    | zero => exact zero_mem _
    | add z z' h h' => exact add_mem h h'
    | mk x y =>
      have hx : x ∈ ⨆ A, StateSpace.part N ℤ Γ A := by
        rw [StateSpace.iSup_part]; exact Submodule.mem_top
      induction hx using Submodule.iSup_induction' with
      | zero => rw [map_zero, LinearMap.zero_apply]; exact zero_mem _
      | add x x' _ _ h h' => rw [map_add, LinearMap.add_apply]; exact add_mem h h'
      | mem A x hx =>
        have hy : y ∈ ⨆ B, StateSpace.part N ℤ Δ B := by
          rw [StateSpace.iSup_part]; exact Submodule.mem_top
        induction hy using Submodule.iSup_induction' with
        | zero => rw [map_zero]; exact zero_mem _
        | add y y' _ _ h h' => rw [map_add]; exact add_mem h h'
        | mem B y hy =>
          exact Submodule.mem_iSup_of_mem (A + B)
            (Submodule.subset_span ⟨A, B, x, y, rfl, hx, hy, rfl⟩)
  rw [← eq_of_le_of_iSupIndep
    (StateSpace.isInternal_part N ℤ Θ).submodule_iSupIndep hle htop J] at hz
  induction hz using Submodule.span_induction with
  | mem z hz => obtain ⟨A, B, x, y, e, hx, hy, rfl⟩ := hz; exact mk A B x y e hx hy
  | zero => exact zero
  | add z z' _ _ h h' => exact add z z' h h'
  | smul c z _ h =>
    induction c using Int.induction_on with
    | zero => rw [zero_smul]; exact zero
    | succ c hc => rw [add_smul, one_smul]; exact add _ _ hc h
    | pred c hc => rw [sub_smul, one_smul, sub_eq_add_neg]; exact add _ _ hc (neg z h)

/-- A bilinear map, precomposed in both arguments. -/
noncomputable def precompose {R A A' B B' M : Type*} [CommRing R] [AddCommGroup A] [AddCommGroup A']
    [AddCommGroup B] [AddCommGroup B'] [AddCommGroup M] [Module R A] [Module R A'] [Module R B]
    [Module R B'] [Module R M] (J : B →ₗ[R] B' →ₗ[R] M) (g : A →ₗ[R] B) (g' : A' →ₗ[R] B') :
    A →ₗ[R] A' →ₗ[R] M :=
  J.compl₁₂ g g'

theorem precompose_apply {R A A' B B' M : Type*} [CommRing R] [AddCommGroup A] [AddCommGroup A']
    [AddCommGroup B] [AddCommGroup B'] [AddCommGroup M] [Module R A] [Module R A'] [Module R B]
    [Module R B'] [Module R M] (J : B →ₗ[R] B' →ₗ[R] M) (g : A →ₗ[R] B) (g' : A' →ₗ[R] B')
    (a : A) (b : A') : precompose J g g' a b = J (g a) (g' b) := rfl

/-- A bilinear map, read off the tensor product that another one identifies. -/
noncomputable def throughJoin {R A A' C M : Type*} [CommRing R] [AddCommGroup A] [AddCommGroup A']
    [AddCommGroup C] [AddCommGroup M] [Module R A] [Module R A'] [Module R C] [Module R M]
    (J : A →ₗ[R] A' →ₗ[R] C) (hJ : Function.Bijective (TensorProduct.lift J))
    (L : A →ₗ[R] A' →ₗ[R] M) : C →ₗ[R] M :=
  (TensorProduct.lift L).comp (LinearEquiv.ofBijective _ hJ).symm.toLinearMap

theorem throughJoin_apply {R A A' C M : Type*} [CommRing R] [AddCommGroup A] [AddCommGroup A']
    [AddCommGroup C] [AddCommGroup M] [Module R A] [Module R A'] [Module R C] [Module R M]
    (J : A →ₗ[R] A' →ₗ[R] C) (hJ : Function.Bijective (TensorProduct.lift J))
    (L : A →ₗ[R] A' →ₗ[R] M) (a : A) (b : A') : throughJoin J hJ L (J a b) = L a b := by
  have e : (LinearEquiv.ofBijective _ hJ).symm (J a b) = a ⊗ₜ[R] b := by
    rw [LinearEquiv.symm_apply_eq]
    rfl
  rw [throughJoin, LinearMap.comp_apply, LinearEquiv.coe_coe, e, TensorProduct.lift.tmul]

variable {D D' D'' E' E'' : DrawnDiagram} (B : Beside D D' D'') {d : ℤ}

/-- The value of a product at a joint state is the join of the values. -/
theorem Beside.chainAt_chainMul {i i' n : ℤ} (h : i + i' = n) (x : D.Chain N ℤ i)
    (y : D'.Chain N ℤ i') (u : D.State) (u' : D'.State) :
    chainAt D'' N n (B.joint (u, u')) (B.chainMul N h x y) =
      B.joinAt N u u' (chainAt D N i u x) (chainAt D' N i' u' y) := by
  by_cases hn : D''.stateDegree (B.joint (u, u')) = n
  · rw [chainAt_of_eq ⟨B.joint (u, u'), hn⟩]
    exact B.chainMul_apply h x y u u' hn
  · rw [chainAt_of_ne hn]
    rw [B.stateDegree_joint] at hn
    by_cases hu : D.stateDegree u = i
    · rw [chainAt_of_ne (r := u') (i := i') (by omega), map_zero]
    · rw [chainAt_of_ne hu, map_zero, LinearMap.zero_apply]

/-- A chain at one state has the degree of its value and the shift. -/
theorem single_mem_chainPart {i j : ℤ} (r : {r : D.State // D.stateDegree r = i})
    {a : StateSpace N ℤ (D.resolution r.1)}
    (ha : a ∈ StateSpace.part N ℤ (D.resolution r.1) (j - D.stateShift N r.1)) :
    (Pi.single r a : D.Chain N ℤ i) ∈ D.chainPart N ℤ i j := by
  classical
  intro s _
  by_cases hs : s = r
  · subst hs; rwa [Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hs]; exact zero_mem _

/-- Additive maps of the chains of diagrams side by side agree when they agree on products. -/
theorem Beside.hom_ext_joinSingle {M : Type*} [AddCommGroup M] {n : ℤ}
    {f g : D''.Chain N ℤ n →+ M}
    (h : ∀ (i i' : ℤ) (hn : i + i' = n) (r : {r : D.State // D.stateDegree r = i})
      (r' : {r : D'.State // D'.stateDegree r = i'}) a b,
      f (B.joinSingle N hn r r' a b) = g (B.joinSingle N hn r r' a b)) : f = g := by
  classical
  refine AddMonoidHom.functions_ext _ _ _ fun t z => ?_
  obtain ⟨t, ht⟩ := t
  obtain ⟨⟨r, r'⟩, rfl⟩ := B.joint.surjective t
  induction z using join_induction (B.webUnion r r') (D.hasIntegralSplitting_resolution N r)
    (D'.hasIntegralSplitting_resolution N r') with
  | zero => rw [Pi.single_zero, map_zero, map_zero]
  | add z z' hz hz' => rw [Pi.single_add, map_add, map_add, hz, hz']
  | mk a b =>
    have hn : D.stateDegree r + D'.stateDegree r' = n := (B.stateDegree_joint r r').symm.trans ht
    have e := h _ _ hn ⟨r, rfl⟩ ⟨r', rfl⟩ a b
    rw [joinSingle, LinearMap.single_apply] at e
    exact e

variable (B' : Beside D E' E'') (f : GradedChainMap N D' E' d)

/-- The images of the products of chains at one state each. -/
noncomputable def Beside.pairImage {n : ℤ} (r : D.State) (r' : D'.State)
    (h : D.stateDegree r + D'.stateDegree r' = n) :
    StateSpace N ℤ (D.resolution r) →ₗ[SymPoly N ℤ]
      StateSpace N ℤ (D'.resolution r') →ₗ[SymPoly N ℤ] E''.Chain N ℤ n :=
  precompose (B'.chainMul N h)
    (LinearMap.single (SymPoly N ℤ) (fun s : {s : D.State // D.stateDegree s = D.stateDegree r} =>
      StateSpace N ℤ (D.resolution s.1)) ⟨r, rfl⟩)
    ((f.toFun (D'.stateDegree r')).comp (LinearMap.single (SymPoly N ℤ)
      (fun s : {s : D'.State // D'.stateDegree s = D'.stateDegree r'} =>
        StateSpace N ℤ (D'.resolution s.1)) ⟨r', rfl⟩))

theorem Beside.pairImage_apply {n : ℤ} (r : D.State) (r' : D'.State)
    (h : D.stateDegree r + D'.stateDegree r' = n) (a : StateSpace N ℤ (D.resolution r))
    (b : StateSpace N ℤ (D'.resolution r')) :
    B'.pairImage f r r' h a b =
      B'.chainMul N h (Pi.single ⟨r, rfl⟩ a) (f.toFun _ (Pi.single ⟨r', rfl⟩ b)) :=
  precompose_apply _ _ _ a b

/-- The image of the chains at one joint state under the identity tensored with `f`. -/
noncomputable def Beside.sideAt (n : ℤ)
    (p : {p : D.State × D'.State // D''.stateDegree (B.joint p) = n}) :
    StateSpace N ℤ (D''.resolution (B.joint (p.1.1, p.1.2))) →ₗ[SymPoly N ℤ] E''.Chain N ℤ n :=
  throughJoin (B.joinAt N p.1.1 p.1.2) (bijective_joinMap _ _ _)
    (B'.pairImage f p.1.1 p.1.2 ((B.stateDegree_joint p.1.1 p.1.2).symm.trans p.2))

/-- The identity tensored with `f`, in one homological degree. -/
noncomputable def Beside.sideFun (n : ℤ) : D''.Chain N ℤ n →ₗ[SymPoly N ℤ] E''.Chain N ℤ n :=
  ∑ p : {p : D.State × D'.State // D''.stateDegree (B.joint p) = n},
    (B.sideAt B' f n p).comp (LinearMap.proj
      (⟨B.joint (p.1.1, p.1.2), p.2⟩ : {r : D''.State // D''.stateDegree r = n}))

theorem Beside.sideFun_joinSingle {i i' n : ℤ} (h : i + i' = n)
    (r : {r : D.State // D.stateDegree r = i}) (r' : {r : D'.State // D'.stateDegree r = i'})
    (a : StateSpace N ℤ (D.resolution r.1)) (b : StateSpace N ℤ (D'.resolution r'.1)) :
    B.sideFun B' f n (B.joinSingle N h r r' a b) =
      B'.chainMul N h (Pi.single r a) (f.toFun i' (Pi.single r' b)) := by
  classical
  obtain ⟨r, rfl⟩ := r
  obtain ⟨r', rfl⟩ := r'
  have hp : D''.stateDegree (B.joint (r, r')) = n := (B.stateDegree_joint r r').trans h
  rw [sideFun, LinearMap.sum_apply, Finset.sum_eq_single ⟨(r, r'), hp⟩ ?_ (by simp)]
  · rw [LinearMap.comp_apply, LinearMap.proj_apply, joinSingle, LinearMap.single_apply,
      Pi.single_eq_same, sideAt]
    exact (throughJoin_apply _ _ _ a b).trans (B'.pairImage_apply f r r' h a b)
  · rintro ⟨⟨s, s'⟩, hs⟩ - hne
    rw [LinearMap.comp_apply, LinearMap.proj_apply, joinSingle, LinearMap.single_apply,
      Pi.single_eq_of_ne fun e => hne (Subtype.ext (B.joint.injective (congrArg Subtype.val e))),
      map_zero]

theorem Beside.sideFun_chainMul {i i' n : ℤ} (h : i + i' = n) (x : D.Chain N ℤ i)
    (y : D'.Chain N ℤ i') :
    B.sideFun B' f n (B.chainMul N h x y) = B'.chainMul N h x (f.toFun i' y) := by
  let L : D.Chain N ℤ i →+ D'.Chain N ℤ i' →+ E''.Chain N ℤ n :=
    AddMonoidHom.mk' (fun x => AddMonoidHom.mk'
      (fun y => B.sideFun B' f n (B.chainMul N h x y)) fun y y' => by rw [map_add, map_add])
      fun x x' => AddMonoidHom.ext fun y => by
        simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, map_add, LinearMap.add_apply]
  let L' : D.Chain N ℤ i →+ D'.Chain N ℤ i' →+ E''.Chain N ℤ n :=
    AddMonoidHom.mk' (fun x => AddMonoidHom.mk'
      (fun y => B'.chainMul N h x (f.toFun i' y)) fun y y' => by rw [map_add, map_add])
      fun x x' => AddMonoidHom.ext fun y => by
        simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, map_add, LinearMap.add_apply]
  have key : L = L' := ext_single₂ fun r a r' b =>
    (congrArg _ (B.chainMul_single h r r' a b)).trans (B.sideFun_joinSingle B' f h r r' a b)
  exact DFunLike.congr_fun (DFunLike.congr_fun key x) y

theorem Beside.sideFun_comm_single {i i' n : ℤ} (hn : i + i' = n)
    (r : {r : D.State // D.stateDegree r = i}) (r' : {r : D'.State // D'.stateDegree r = i'})
    (a : StateSpace N ℤ (D.resolution r.1)) (b : StateSpace N ℤ (D'.resolution r'.1)) :
    E''.differential N ℤ n (n + 1) (B.sideFun B' f n (B.joinSingle N hn r r' a b)) =
      B.sideFun B' f (n + 1) (D''.differential N ℤ n (n + 1) (B.joinSingle N hn r r' a b)) := by
  rw [B.sideFun_joinSingle, B'.differential_chainMul hn, ← B.chainMul_single hn r r',
    B.differential_chainMul hn, map_add, map_zsmul, B.sideFun_chainMul, B.sideFun_chainMul,
    ← LinearMap.comp_apply (E'.differential N ℤ i' (i' + 1)) (f.toFun i'), f.comm,
    LinearMap.comp_apply]

theorem Beside.sideFun_comm (n : ℤ) (z : D''.Chain N ℤ n) :
    E''.differential N ℤ n (n + 1) (B.sideFun B' f n z) =
      B.sideFun B' f (n + 1) (D''.differential N ℤ n (n + 1) z) :=
  DFunLike.congr_fun (B.hom_ext_joinSingle (f := AddMonoidHom.mk'
      (fun z => E''.differential N ℤ n (n + 1) (B.sideFun B' f n z))
      fun z z' => by rw [map_add, map_add])
    (g := AddMonoidHom.mk' (fun z => B.sideFun B' f (n + 1) (D''.differential N ℤ n (n + 1) z))
      fun z z' => by rw [map_add, map_add])
    fun _ _ hn r r' a b => B.sideFun_comm_single B' f hn r r' a b) z

theorem Beside.sideFun_single_join {n : ℤ} (r : D.State) (r' : D'.State)
    (hn : D''.stateDegree (B.joint (r, r')) = n) (a : StateSpace N ℤ (D.resolution r))
    (b : StateSpace N ℤ (D'.resolution r')) :
    B.sideFun B' f n (LinearMap.single (SymPoly N ℤ)
      (fun s : {r : D''.State // D''.stateDegree r = n} => StateSpace N ℤ (D''.resolution s.1))
      ⟨B.joint (r, r'), hn⟩ (B.joinAt N r r' a b)) =
      B'.chainMul N ((B.stateDegree_joint r r').symm.trans hn) (Pi.single ⟨r, rfl⟩ a)
        (f.toFun (D'.stateDegree r') (Pi.single ⟨r', rfl⟩ b)) :=
  B.sideFun_joinSingle B' f ((B.stateDegree_joint r r').symm.trans hn) ⟨r, rfl⟩ ⟨r', rfl⟩ a b

theorem Beside.sideFun_single_join_mem {n J A A' : ℤ} (r : D.State) (r' : D'.State)
    (hn : D''.stateDegree (B.joint (r, r')) = n)
    (hA : A + A' = J - D''.stateShift N (B.joint (r, r')))
    {a : StateSpace N ℤ (D.resolution r)} (ha : a ∈ StateSpace.part N ℤ (D.resolution r) A)
    {b : StateSpace N ℤ (D'.resolution r')}
    (hb : b ∈ StateSpace.part N ℤ (D'.resolution r') A') :
    B.sideFun B' f n (LinearMap.single (SymPoly N ℤ)
      (fun s : {r : D''.State // D''.stateDegree r = n} => StateSpace N ℤ (D''.resolution s.1))
      ⟨B.joint (r, r'), hn⟩ (B.joinAt N r r' a b)) ∈ E''.chainPart N ℤ n (J + d) := by
  rw [B.sideFun_single_join,
    show J + d = A + D.stateShift N r + (A' + D'.stateShift N r' + d) by
      have := B.stateShift_joint N r r'; linarith]
  exact B'.chainMul_mem_chainPart _ (single_mem_chainPart ⟨r, rfl⟩ (by rwa [add_sub_cancel_right]))
    (f.shifts _ _ _ (single_mem_chainPart ⟨r', rfl⟩ (by rwa [add_sub_cancel_right])))

theorem Beside.sideFun_mem {n J : ℤ} {z : D''.Chain N ℤ n} (hz : z ∈ D''.chainPart N ℤ n J) :
    B.sideFun B' f n z ∈ E''.chainPart N ℤ n (J + d) := by
  classical
  rw [← Finset.univ_sum_single z, map_sum]
  refine Submodule.sum_mem _ fun t _ => ?_
  have ht := hz t trivial
  generalize z t = w at ht ⊢
  obtain ⟨t, hn⟩ := t
  obtain ⟨⟨r, r'⟩, rfl⟩ := B.joint.surjective t
  let L := (B.sideFun B' f n).comp (LinearMap.single (SymPoly N ℤ)
    (fun s : {r : D''.State // D''.stateDegree r = n} => StateSpace N ℤ (D''.resolution s.1))
    ⟨B.joint (r, r'), hn⟩)
  show L w ∈ _
  refine part_induction (B.webUnion r r') (D.hasIntegralSplitting_resolution N r)
    (D'.hasIntegralSplitting_resolution N r')
    (P := fun w => L w ∈ E''.chainPart N ℤ n (J + d)) ?_ ?_ ?_ ?_ ht
  · rw [map_zero]
    exact zero_mem _
  · intro w w' h h'
    rw [map_add]
    exact add_mem h h'
  · intro w h
    rw [map_neg]
    exact neg_mem h
  · intro A A' a b hAA ha hb
    exact B.sideFun_single_join_mem B' f r r' hn hAA ha hb

/-- The identity tensored with `f`. -/
noncomputable def Beside.sideMap : GradedChainMap N D'' E'' d where
  toFun := B.sideFun B' f
  comm i i' := by
    by_cases h : i' = i + 1
    · subst h
      exact LinearMap.ext fun z => B.sideFun_comm B' f i z
    · rw [(E''.isComplex N ℤ).2.2.2 i i' h, (D''.isComplex N ℤ).2.2.2 i i' h, LinearMap.zero_comp,
        LinearMap.comp_zero]
  shifts _ _ _ hz := B.sideFun_mem B' f hz

theorem Beside.sideMap_component (r : D.State) (r' : D'.State) (u : D.State) (u' : E'.State)
    (a : StateSpace N ℤ (D.resolution r)) (b : StateSpace N ℤ (D'.resolution r')) :
    (B.sideMap B' f).component (B.joint (r, r')) (B'.joint (u, u')) (B.joinAt N r r' a b) =
      B'.joinAt N u u' (chainAt D N (D.stateDegree r) u (Pi.single ⟨r, rfl⟩ a))
        (f.component r' u' b) := by
  rw [← chainAt_toFun_single (B.sideMap B' f) ⟨B.joint (r, r'), rfl⟩]
  refine (congrArg _ (B.sideFun_single_join B' f r r' rfl a b)).trans ?_
  rw [B'.chainAt_chainMul, chainAt_toFun_single f ⟨r', rfl⟩]

/-- **A chain map of the right diagram extends to the whole**, as the identity tensored with
it. -/
theorem Beside.exists_rightChainMap :
    ∃ G : GradedChainMap N D'' E'' d,
      (∀ (r u : D.State) r' u', u ≠ r →
        G.component (B.joint (r, r')) (B'.joint (u, u')) = 0) ∧
      ∀ (r : D.State) r' u x y,
        G.component (B.joint (r, r')) (B'.joint (r, u))
            (joinMap (B.webUnion r r') (D.hasIntegralSplitting_resolution N r)
              (D'.hasIntegralSplitting_resolution N r') x y) =
          joinMap (B'.webUnion r u) (D.hasIntegralSplitting_resolution N r)
            (E'.hasIntegralSplitting_resolution N u) x (f.component r' u y) := by
  classical
  refine ⟨B.sideMap B' f, fun r u r' u' hu => LinearMap.ext fun z => ?_, fun r r' u x y => ?_⟩
  · rw [LinearMap.zero_apply]
    induction z using join_induction (B.webUnion r r') (D.hasIntegralSplitting_resolution N r)
      (D'.hasIntegralSplitting_resolution N r') with
    | zero => rw [map_zero]
    | add z z' h h' => rw [map_add, h, h', add_zero]
    | mk a b =>
      refine (B.sideMap_component B' f r r' u u' a b).trans ?_
      rw [chainAt_single_ne _ hu, map_zero, LinearMap.zero_apply]
  · refine (B.sideMap_component B' f r r' r u x y).trans ?_
    rw [chainAt_of_eq (i := D.stateDegree r) ⟨r, rfl⟩, Pi.single_eq_same]

/-- The product of a diagram side by side does not depend on the bookkeeping. -/
theorem Beside.mul_eq_splitMul (k : Type) [CommRing k] (hs : IsSideBySide D D' D'')
    (x : KhR N k D) (y : KhR N k D') : B.mul N k x y = splitMul N k hs x y := by
  induction x using classOf_induction with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add x x' h h' => simp only [map_add, LinearMap.add_apply, h, h']
  | single i j c =>
    induction y using classOf_induction with
    | zero => simp only [map_zero]
    | add y y' h h' => simp only [map_add, h, h']
    | single i' j' c' =>
      exact (splitMul_eq N k hs B.uncolouredL B.uncolouredR B.uncoloured
        (B.isSplitProduct_mul k (p := (i, j)) (q := (i', j')) ⟨_, rfl⟩ ⟨_, rfl⟩)).symm

/-- **A map that acts on the right factor of joins acts on the right factor of the split
product.** -/
theorem Beside.homologyMap_rightChainMap (k : Type) [CommRing k] {G : GradedChainMap N D'' E'' d}
    (zero : ∀ (r u : D.State) r' u', u ≠ r →
      G.component (B.joint (r, r')) (B'.joint (u, u')) = 0)
    (hjoin : ∀ (r : D.State) r' u x y,
      G.component (B.joint (r, r')) (B'.joint (r, u))
          (joinMap (B.webUnion r r') (D.hasIntegralSplitting_resolution N r)
            (D'.hasIntegralSplitting_resolution N r') x y) =
        joinMap (B'.webUnion r u) (D.hasIntegralSplitting_resolution N r)
          (E'.hasIntegralSplitting_resolution N u) x (f.component r' u y))
    (hs : IsSideBySide D D' D'') (hs' : IsSideBySide D E' E'') (x : KhR N k D)
    (y : KhR N k D') :
    G.homologyMap k (splitMul N k hs x y) = splitMul N k hs' x (f.homologyMap k y) := by
  classical
  rw [← B.mul_eq_splitMul k hs, ← B'.mul_eq_splitMul k hs']
  have hcomp : ∀ r r' u u' a b, G.component (B.joint (r, r')) (B'.joint (u, u'))
      (B.joinAt N r r' a b) = B'.joinAt N u u' ((idChainMap N D).component r u a)
        (f.component r' u' b) := fun r r' u u' a b => by
    rw [idChainMap_component]
    by_cases hu : u = r
    · subst hu
      rw [chainAt_of_eq (i := D.stateDegree u) ⟨u, rfl⟩, Pi.single_eq_same]
      exact hjoin u r' u' a b
    · rw [zero r u r' u' hu, LinearMap.zero_apply, chainAt_single_ne _ hu, map_zero,
        LinearMap.zero_apply]
  exact (B.homologyMap_mul k B' (idChainMap N D) f G (zero_add d) hcomp x y).trans
    (by rw [homologyMap_idChainMap])

end FurtherProofs.SplitProduct
