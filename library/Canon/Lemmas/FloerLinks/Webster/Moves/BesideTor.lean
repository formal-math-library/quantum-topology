/-
A cut resolution of a box with strands beside it, tensored with a crossing inside the box.
-/
import Canon.Lemmas.FloerLinks.Webster.BimoduleTensor
import Canon.Lemmas.FloerLinks.Webster.Moves.BesideTensor
import Canon.Lemmas.FloerLinks.Webster.Moves.BimoduleCut
import Canon.Lemmas.FloerLinks.Webster.Moves.CutTransfer

/-!
# A crossing inside a box with strands beside it

Let the bimodule `X` be the box `L` with strands beside it and `Y` the crossing `B` of the box
followed by strands beside it. A cut resolution of `L` that after tensoring with `B` has its only
homology at the cut, the shifted box `L'`, gives the same for every cut resolution of `X` by
bimodules tensored with `Y`: its homology is `L'` with strands beside it. The action on the left
comes along, as lifts of a map agree on the cycles at the cut.

## Main definitions

* `FloerLinks.Webster.BoxBeside.resolution`: the resolution of `X` from one of `L`.

## Main results

* `FloerLinks.Webster.BoxBeside.isTorAcyclic_term`
* `FloerLinks.Webster.BoxBeside.isExactBelow`
* `FloerLinks.Webster.BoxBeside.exists_cycles_hom`
-/

noncomputable section

universe u v

open CategoryTheory MulOpposite BalancedTensorProduct RightGradedModuleCat
  RightGradedModuleCat.GradedBimodule

namespace FloerLinks.Webster

variable {k : Type v} [Field k] {A P P' R R' : Type u} [Ring A] [Algebra k A] [Ring P] [Algebra k P]
  [Ring P'] [Algebra k P'] [Ring R] [Algebra k R] [Ring R'] [Algebra k R']
  {𝒜 : ℤ → Submodule k A} {𝒟 : ℤ → Submodule k P} {𝒟' : ℤ → Submodule k P'}
  {ℛ : ℤ → Submodule k R} {ℛ' : ℤ → Submodule k R'}

attribute [local instance] tensorLeftModule tensorRightModule

section Maps

variable [GradedAlgebra 𝒟] [GradedAlgebra ℛ] {ι : P →ₙₐ[k] R}

omit [GradedAlgebra 𝒟] [GradedAlgebra ℛ] in
/-- The map of a morphism of right modules is the map of balanced tensor products. -/
theorem tensorMap_eq_map {G : GradedBimodule 𝒟 ℛ ℤ} {M N : RightGradedModuleCat 𝒟 ℤ} (f : M ⟶ N)
    (z : BalancedTensorProduct P M G.carrier) :
    tensorMap G f z = map f.1 LinearMap.id z := by
  induction z using tmul_induction with
  | zero => simp
  | tmul m g => rfl
  | add a b ha hb => rw [map_add, map_add, ha, hb]

/-- A right module of the box with strands beside it. -/
abbrev besideModule (hι : ∀ n, ∀ a ∈ 𝒟 n, ι a ∈ ℛ n) (T : RightGradedModuleCat 𝒟 ℤ) :
    RightGradedModuleCat ℛ ℤ where
  carrier := BalancedTensorProduct P T (BesideStrip ι)
  isModule := tensorRightModule
  deg := tensorDeg (besideBimodule ι hι) T
  isInternal := isInternal_tensorDeg (besideBimodule ι hι) T
  smul_mem := rightAct_mem (besideBimodule ι hι) T

/-- A map of right modules of the box, with strands beside it. -/
def besideMap (hι : ∀ n, ∀ a ∈ 𝒟 n, ι a ∈ ℛ n) {M N : RightGradedModuleCat 𝒟 ℤ} (f : M ⟶ N) :
    besideModule hι M ⟶ besideModule hι N :=
  ⟨mapRightLinear f.1, fun z x hx =>
    (tensorMap_eq_map (G := besideBimodule ι hι) f x) ▸ tensorMap_mem (besideBimodule ι hι) f z hx⟩

/-- The box with strands beside it, as a map keeping degrees. -/
def boxHom (hι : ∀ n, ∀ a ∈ 𝒟 n, ι a ∈ ℛ n) {L : RightGradedModuleCat 𝒟 ℤ}
    {X : RightGradedModuleCat ℛ ℤ} (pr : L →+ X)
    (h : ∀ a l, pr (op a • l) = op (ι a) • pr l) (hpr : ∀ z, ∀ l ∈ L.deg z, pr l ∈ X.deg z) :
    besideModule hι L ⟶ X :=
  ⟨{ toFun := boxTensor pr h, map_add' := map_add _, map_smul' := boxTensor_op_smul }, fun z x hx => by
    induction hx using AddSubgroup.closure_induction with
    | mem x hmem =>
      obtain ⟨a, b, l, hl, j, hj, rfl, rfl⟩ := hmem
      have := X.smul_mem (n := b) hj (hpr a l hl)
      rwa [Int.cast_id] at this
    | zero => exact (map_zero (boxTensor pr h)).symm ▸ zero_mem _
    | add x y _ _ hx hy => exact (map_add (boxTensor pr h) x y).symm ▸ add_mem hx hy
    | neg x _ hx => exact (map_neg (boxTensor pr h) x).symm ▸ neg_mem hx⟩

end Maps

/-- An element acting beside the box, on the right module `T ⊗ strands`. -/
def tensorMulLeft {ι : P →ₙₐ[k] R} (c : R) (hc : ∀ x, c * ι x = ι x * c) (T : Type u)
    [AddCommGroup T] [Module Pᵐᵒᵖ T] :
    BalancedTensorProduct P T (BesideStrip ι) →ₗ[Rᵐᵒᵖ]
      BalancedTensorProduct P T (BesideStrip ι) where
  toFun := map LinearMap.id (BesideStrip.mulLeft c hc)
  map_add' := map_add _
  map_smul' b z := by
    rw [RingHom.id_apply]
    induction z using tmul_induction with
    | zero => simp
    | tmul r j =>
      rw [smul_tmul_right, map_tmulHom, map_tmulHom, smul_tmul_right]
      exact congrArg (tmulHom P T _ r) (BesideStrip.ext (mul_assoc _ _ _).symm)
    | add a a' ha ha' => rw [smul_add, map_add, map_add, smul_add, ha, ha']

omit [Algebra k A] in
/-- An element above that acts as one beside the box does so on all of the box with strands. -/
theorem boxTensor_mulLeft {ι : P →ₙₐ[k] R} {L X : Type u} [AddCommGroup L] [Module Pᵐᵒᵖ L]
    [AddCommGroup X] [Module Rᵐᵒᵖ X] [Module A X] [SMulCommClass A Rᵐᵒᵖ X] {pr : L →+ X}
    {h : ∀ a l, pr (op a • l) = op (ι a) • pr l} {a : A} {c : R}
    (hc : ∀ x, c * ι x = ι x * c) (ha : ∀ l, a • pr l = op c • pr l)
    (z : BalancedTensorProduct P L (BesideStrip ι)) :
    boxTensor pr h (map LinearMap.id (BesideStrip.mulLeft c hc) z) = a • boxTensor pr h z := by
  induction z using tmul_induction with
  | zero => simp
  | tmul l j =>
    rw [map_tmulHom, LinearMap.id_apply, boxTensor_tmul, boxTensor_tmul, BesideStrip.val_mulLeft,
      op_mul, mul_smul, ← ha, smul_comm a (op j.val)]
  | add z w hz hw => rw [map_add, map_add, map_add, smul_add, hz, hw]

variable {ι : P →ₙₐ[k] R} {ι' : P' →ₙₐ[k] R'} {L : RightGradedModuleCat 𝒟 ℤ}
  {L' : RightGradedModuleCat 𝒟' ℤ} {X : GradedBimodule 𝒜 ℛ ℤ} {W : GradedBimodule 𝒜 ℛ' ℤ}
  {B : GradedBimodule 𝒟 𝒟' ℤ} {Y : GradedBimodule ℛ ℛ' ℤ} {t : ℕ}

namespace BoxBeside

variable [GradedAlgebra 𝒟] [GradedAlgebra ℛ] (hX : BoxBeside ι L X)
  (hι : ∀ n, ∀ a ∈ 𝒟 n, ι a ∈ ℛ n) [Module.Projective P (BesideStrip ι)]

/-- A cut resolution of the box with strands beside it is one of the whole. -/
abbrev resolution (R₀ : RightCutResolution L t) : RightCutResolution X.toRight t where
  term q := besideModule hι (R₀.term q)
  d q := besideMap hι (R₀.d q)
  aug := besideMap hι R₀.aug ≫ boxHom hι hX.pr hX.pr_smul hX.pr_mem
  surjective_aug := fun x => by
    obtain ⟨z, rfl⟩ := hX.bijective.2 x
    obtain ⟨w, rfl⟩ := map_surjective (g := (LinearMap.id : BesideStrip ι →ₗ[P] BesideStrip ι))
      R₀.surjective_aug Function.surjective_id z
    exact ⟨w, rfl⟩
  exact_aug := fun z =>
    (map_eq_zero_iff (boxTensor hX.pr hX.pr_smul) hX.bijective.1).trans
      (exact_map_projective_right (N := BesideStrip ι) R₀.exact_aug z)
  exact q := exact_map_projective_right (N := BesideStrip ι) (R₀.exact q)
  subsingleton q hq := subsingleton_of_forall_eq 0 fun z => by
    have := R₀.subsingleton q hq
    induction z using tmul_induction with
    | zero => rfl
    | tmul r j => rw [Subsingleton.elim r 0, map_zero, AddMonoidHom.zero_apply]
    | add a b ha hb => rw [ha, hb, add_zero]
  projective q hq := by
    have := R₀.projective q hq
    exact projective_tensor_right (M := R₀.term q) (X := BesideStrip ι)

variable (hY : CrossBeside ι ι' B Y) [Module.Projective P' (BesideStrip ι')]
  (R₀ : RightCutResolution L t) (S : BimoduleCutResolution X t)

include hX hι hY in
/-- **The last term has no higher `Tor` with the crossing.** -/
theorem isTorAcyclic_term (hTor : IsTorAcyclic P (R₀.term t) B.carrier) :
    IsTorAcyclic R (S.term t).carrier Y.carrier :=
  S.right.isTorAcyclic_term_iff.2 <| (hX.resolution hι R₀).isTorAcyclic_term_iff.1 fun n =>
    (torVanishes_tensor_iff (M := R₀.term t) (X := BesideStrip ι) (N := Y.carrier) n).2
      ((hTor n).tensor_projective.congr_right hY.placedEquiv)

omit [Module.Projective P' (BesideStrip ι')] in
/-- The differential on the crossed resolution. -/
theorem crossEquiv_d (q : ℕ)
    (z : BalancedTensorProduct P' (BalancedTensorProduct P (R₀.term (q + 1)) B.carrier)
      (BesideStrip ι')) :
    map ((hX.resolution hι R₀).d q).1 LinearMap.id (hY.crossEquiv _ z) =
      hY.crossEquiv _ (map (mapRightLinear (R₀.d q).1) LinearMap.id z) := by
  rw [hY.crossEquiv_map]
  rfl

include hX hι hY in
/-- **Below the cut the crossed resolution is exact.** -/
theorem isExactBelow (hex : R₀.IsExactBelow B.carrier) : S.right.IsExactBelow Y.carrier := by
  refine RightCutResolution.IsExactBelow.transfer (R := hX.resolution hι R₀)
    ⟨fun ht x => ?_, fun q hq x => ?_⟩
  · obtain ⟨z, rfl⟩ := (hY.crossEquiv _).surjective x
    obtain ⟨w, rfl⟩ := map_surjective (φ := mapRightLinear (X := B.carrier) (R₀.d 0).1)
      (g := (LinearMap.id : BesideStrip ι' →ₗ[P'] BesideStrip ι')) (hex.1 ht)
      Function.surjective_id z
    exact ⟨hY.crossEquiv _ w, crossEquiv_d hX hι hY R₀ 0 w⟩
  · obtain ⟨z, rfl⟩ := (hY.crossEquiv _).surjective x
    have he := exact_map_projective_right (N := BesideStrip ι')
      (f := mapRightLinear (X := B.carrier) (R₀.d (q + 1)).1)
      (g := mapRightLinear (X := B.carrier) (R₀.d q).1) (hex.2 q hq) z
    rw [crossEquiv_d]
    refine (map_eq_zero_iff _ (hY.crossEquiv _).injective).trans (he.trans ?_)
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨hY.crossEquiv _ w, crossEquiv_d hX hι hY R₀ (q + 1) w⟩
    · rintro ⟨y, hy⟩
      obtain ⟨w, rfl⟩ := (hY.crossEquiv _).surjective y
      rw [crossEquiv_d] at hy
      exact ⟨w, (hY.crossEquiv _).injective hy⟩

/-- An element beside the box lifts the element above that it is. -/
theorem isLift_tensorMulLeft {x : A} {c : R} (hc : ∀ y, c * ι y = ι y * c)
    (hx : ∀ l, x • hX.pr l = op c • hX.pr l) :
    RightCutResolution.IsLift (R := hX.resolution hι R₀) (R' := hX.resolution hι R₀)
      (BimoduleCutResolution.leftMap X x) fun q => tensorMulLeft c hc (R₀.term q) := by
  refine ⟨fun (z : BalancedTensorProduct P (R₀.term 0) (BesideStrip ι)) => ?_,
    fun q (z : BalancedTensorProduct P (R₀.term (q + 1)) (BesideStrip ι)) => ?_⟩
  · show boxTensor hX.pr hX.pr_smul (map R₀.aug.1 LinearMap.id
        (map LinearMap.id (BesideStrip.mulLeft c hc) z)) =
      x • boxTensor hX.pr hX.pr_smul (map R₀.aug.1 LinearMap.id z)
    rw [← boxTensor_mulLeft hc hx, map_map, map_map, LinearMap.comp_id, LinearMap.id_comp,
      LinearMap.id_comp, LinearMap.comp_id]
  · show map (R₀.d q).1 LinearMap.id (map LinearMap.id (BesideStrip.mulLeft c hc) z) =
      map LinearMap.id (BesideStrip.mulLeft c hc) (map (R₀.d q).1 LinearMap.id z)
    rw [map_map, map_map, LinearMap.comp_id, LinearMap.id_comp, LinearMap.id_comp,
      LinearMap.comp_id]

/-- The cycles of the crossed resolution. -/
theorem crossEquiv_mem_cycles {M : Type u} [AddCommGroup M] [Module P'ᵐᵒᵖ M] (q : ℕ)
    (φ : M →ₗ[P'ᵐᵒᵖ] BalancedTensorProduct P (R₀.term q) B.carrier)
    (hφr : Set.range φ = R₀.cycles B.carrier q)
    (z : BalancedTensorProduct P' (BalancedTensorProduct P (R₀.term q) B.carrier)
      (BesideStrip ι')) :
    hY.crossEquiv _ z ∈ (hX.resolution hι R₀).cycles Y.carrier q ↔
      z ∈ Set.range (map φ (LinearMap.id : BesideStrip ι' →ₗ[P'] BesideStrip ι')) := by
  cases q with
  | zero =>
    exact ⟨fun _ => map_surjective (Set.range_eq_univ.1 (hφr.trans (by
      simp [RightCutResolution.cycles]))) Function.surjective_id z, fun _ => trivial⟩
  | succ q =>
    have hexact : Function.Exact φ (mapRightLinear (B := P') (X := B.carrier) (R₀.d q).1) := fun w => by
      rw [hφr]
      rfl
    show map ((hX.resolution hι R₀).d q).1 LinearMap.id (hY.crossEquiv _ z) = 0 ↔ _
    rw [crossEquiv_d]
    exact (map_eq_zero_iff _ (hY.crossEquiv _).injective).trans (exact_map_projective_right hexact z)

variable [GradedAlgebra 𝒟'] [GradedAlgebra ℛ'] (hW : BoxBeside ι' L' W)
  (hι' : ∀ n, ∀ a ∈ 𝒟' n, ι' a ∈ ℛ' n) (a : ℤ)

omit [Module.Projective P (BesideStrip ι)] [Module.Projective P' (BesideStrip ι')] in
/-- Degrees through the crossing. -/
theorem crossEquiv_map_mem (φ : L' →ₗ[P'ᵐᵒᵖ] BalancedTensorProduct P (R₀.term t) B.carrier)
    (hφd : ∀ z, ∀ l ∈ L'.deg z, φ l ∈ tensorDeg B (R₀.term t) (z + a)) {z : ℤ}
    {x : BalancedTensorProduct P' L' (BesideStrip ι')}
    (hx : x ∈ tensorDeg (besideBimodule ι' hι') L' z) :
    hY.crossEquiv _ (map φ LinearMap.id x) ∈
      tensorDeg Y (besideModule hι (R₀.term t)) (z + a) := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hmem =>
    obtain ⟨c, d, l, hl, j, hj, rfl, rfl⟩ := hmem
    let Φ : BalancedTensorProduct P (R₀.term t) B.carrier →+
        BalancedTensorProduct R (BalancedTensorProduct P (R₀.term t) (BesideStrip ι)) Y.carrier :=
      (hY.crossEquiv (R₀.term t)).toAddMonoidHom.comp
        ((BalancedTensorProduct.tmulHom P' (BalancedTensorProduct P (R₀.term t) B.carrier)
          (BesideStrip ι')).flip j)
    show Φ (φ l) ∈ _
    generalize φ l = y, hφd c l hl = hy
    induction hy using AddSubgroup.closure_induction with
    | mem y hmem =>
      obtain ⟨e, f, r, hr, b, hb, he, rfl⟩ := hmem
      refine AddSubgroup.subset_closure ⟨e + 0, f + d, _,
        AddSubgroup.subset_closure ⟨e, 0, r, hr, BesideStrip.one ι,
          hι 0 1 SetLike.GradedOne.one_mem, rfl, rfl⟩, op j.val • hY.κ b, ?_, by omega, rfl⟩
      have := Y.op_smul_mem (n := d) hj (hY.κ_mem f b hb)
      rwa [Int.cast_id] at this
    | zero => exact (map_zero Φ).symm ▸ zero_mem _
    | add y y' _ _ hy hy' => exact (map_add Φ y y').symm ▸ add_mem hy hy'
    | neg y _ hy => exact (map_neg Φ y).symm ▸ neg_mem hy
  | zero =>
    exact (map_zero ((hY.crossEquiv _).toAddMonoidHom.comp (map φ LinearMap.id))).symm ▸ zero_mem _
  | add x y _ _ hx hy =>
    exact (map_add ((hY.crossEquiv _).toAddMonoidHom.comp (map φ LinearMap.id)) x y).symm ▸
      add_mem hx hy
  | neg x _ hx =>
    exact (map_neg ((hY.crossEquiv _).toAddMonoidHom.comp (map φ LinearMap.id)) x).symm ▸
      neg_mem hx

include hX hW hι hι' hY in
/-- **The box after the crossing with strands beside it is the cycles at the cut**, with the
action on the left. -/
theorem exists_cycles_hom (hrest : ∀ x : A, ∃ c c', IsRestPair hX hW hY x c c')
    (φ : L' →ₗ[P'ᵐᵒᵖ] BalancedTensorProduct P (R₀.term t) B.carrier) (hφ : Function.Injective φ)
    (hφr : Set.range φ = R₀.cycles B.carrier t)
    (hφd : ∀ z, ∀ l ∈ L'.deg z, φ l ∈ tensorDeg B (R₀.term t) (z + a)) :
    ∃ ζ : W.shift a ⟶ prodBimodule (S.term t) Y,
      Function.Injective ζ.1 ∧ Set.range ζ.1 =
        ((S.right.cycles Y.carrier t : AddSubgroup (BalancedTensorProduct R (S.term t).carrier
          Y.carrier)) : Set (BalancedTensorProduct R (S.term t).carrier Y.carrier)) := by
  let e := AddEquiv.ofBijective (boxTensor hW.pr hW.pr_smul) hW.bijective
  let θ : W.carrier →+ BalancedTensorProduct R ((hX.resolution hι R₀).term t) Y.carrier :=
    ((hY.crossEquiv (R₀.term t)).toAddMonoidHom.comp (map φ LinearMap.id)).comp
      e.symm.toAddMonoidHom
  have hθ : ∀ x, θ (e x) = hY.crossEquiv _ (map φ LinearMap.id x) := fun x => by
    show hY.crossEquiv _ (map φ LinearMap.id (e.symm (e x))) = _
    rw [e.symm_apply_apply]
  have hθinj : Function.Injective θ := ((hY.crossEquiv _).injective.comp
    (injective_map_of_projective_right hφ)).comp e.symm.injective
  have hθr : Set.range θ = (hX.resolution hι R₀).cycles Y.carrier t := Set.ext fun y => by
    obtain ⟨z, rfl⟩ := (hY.crossEquiv _).surjective y
    show (∃ w, θ w = _) ↔ hY.crossEquiv _ z ∈ (hX.resolution hι R₀).cycles Y.carrier t
    rw [crossEquiv_mem_cycles hX hι hY R₀ t φ hφr z, e.surjective.exists]
    exact exists_congr fun x => by rw [hθ]; exact (hY.crossEquiv _).injective.eq_iff
  obtain ⟨G, hG⟩ := RightCutResolution.exists_lift (hX.resolution hι R₀) S.right (𝟙 X.toRight)
  obtain ⟨F, hF⟩ := RightCutResolution.exists_lift S.right (hX.resolution hι R₀) (𝟙 X.toRight)
  have hbij := hG.bijOn (H := Y.carrier) hF rfl rfl
  refine ⟨⟨(map (G t).1 LinearMap.id).comp θ, fun x w => ?_, fun b w => ?_, fun z w hw => ?_⟩,
    fun x y h => hθinj (hbij.injOn (hθr ▸ Set.mem_range_self x) (hθr ▸ Set.mem_range_self y) h), ?_⟩
  · obtain ⟨c, c', hp⟩ := hrest x
    obtain ⟨z, rfl⟩ := e.surjective w
    show map (G t).1 LinearMap.id (θ (x • e z)) =
      leftAct (S.term t) Y x (map (G t).1 LinearMap.id (θ (e z)))
    have hΛ := hX.isLift_tensorMulLeft hι R₀ hp.comm hp.smul_pr
    have h1 : e (map LinearMap.id (BesideStrip.mulLeft c' hp.comm') z) = x • e z :=
      boxTensor_mulLeft (h := hW.pr_smul) hp.comm' hp.smul_pr' z
    rw [← h1, hθ, hθ, map_map (g := BesideStrip.mulLeft c' hp.comm'), LinearMap.comp_id,
      LinearMap.id_comp, show map φ (BesideStrip.mulLeft c' hp.comm') z =
        map LinearMap.id (BesideStrip.mulLeft c' hp.comm') (map φ LinearMap.id z) by
          rw [map_map, LinearMap.id_comp, LinearMap.comp_id],
      hY.crossEquiv_mulLeft hp.comm hp.comm' hp.smul_κ _ (tensorMulLeft c hp.comm (R₀.term t))
        fun _ _ => rfl]
    have hz : hY.crossEquiv _ (map φ LinearMap.id z) ∈ (hX.resolution hι R₀).cycles Y.carrier t :=
      (Set.ext_iff.1 hθr _).1 ⟨e z, hθ z⟩
    refine ((map_id_map_id (G t).1 _).trans (((hG.comp hΛ).map_eq_map
      ((S.isLift_leftMap x).comp hG) hz).trans (map_id_map_id _ _).symm)).trans ?_
    generalize map (G t).1 LinearMap.id (hY.crossEquiv _ (map φ LinearMap.id z)) = v
    induction v using tmul_induction with
    | zero => simp
    | tmul m y => rfl
    | add v v' hv hv' => rw [map_add, map_add, hv, hv']
  · obtain ⟨z, rfl⟩ := e.surjective w
    obtain ⟨b, rfl⟩ := MulOpposite.op_surjective b
    show map (G t).1 LinearMap.id (θ (op b • e z)) =
      rightAct (op b) (map (G t).1 LinearMap.id (θ (e z)))
    have h1 : e (rightAction (op b) z) = op b • e z := boxTensor_op_smul (h := hW.pr_smul) (op b) z
    rw [← h1, hθ, hθ]
    clear h1
    induction z using tmul_induction with
    | zero => simp
    | tmul l j =>
      show map (G t).1 LinearMap.id (hY.crossEquiv _ (tmulHom P' _ _ (φ l) (op b • j))) =
        rightAct (op b) (map (G t).1 LinearMap.id (hY.crossEquiv _ (tmulHom P' _ _ (φ l) j)))
      induction φ l using tmul_induction with
      | zero => simp
      | tmul r y =>
        rw [hY.crossEquiv_tmul, hY.crossEquiv_tmul, BesideStrip.val_op_smul, op_mul, mul_smul]
        rfl
      | add u u' hu hu' => simp only [map_add, AddMonoidHom.add_apply, hu, hu']
    | add u u' hu hu' => simp only [map_add, hu, hu']
  · obtain ⟨x, rfl⟩ := e.surjective w
    show map (G t).1 LinearMap.id (θ (e x)) ∈ tensorDeg Y (S.term t).toRight z
    have hx : x ∈ tensorDeg (besideBimodule ι' hι') L' (z - a) := by
      have h := RightGradedModuleCat.map_proj _ (boxHom hι' hW.pr hW.pr_smul hW.pr_mem (X := W.toRight))
        (z - a) x
      rw [← hW.bijective.1 (h.trans (W.toRight.proj_of_mem hw))]
      exact RightGradedModuleCat.proj_mem (besideModule hι' L') (z - a) x
    have h := crossEquiv_map_mem hι hY R₀ hι' a φ hφd hx
    rw [sub_add_cancel] at h
    rw [hθ, ← tensorMap_eq_map (G t)]
    exact tensorMap_mem Y (G t) z h
  · show Set.range (map (G t).1 LinearMap.id ∘ θ) = _
    rw [Set.range_comp, hθr, hbij.image_eq]

end BoxBeside

end FloerLinks.Webster

end
