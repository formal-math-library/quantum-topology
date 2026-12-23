/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.CompactThom.TwistedThom
import Canon.Lemmas.KTheory.FHT.FinitePushforward
import Canon.Lemmas.KTheory.FHT.ThomPush
import Canon.Lemmas.KTheory.FHT.ThomRestrict
import Canon.Lemmas.KTheory.FiniteClasses
import Canon.Lemmas.KTheory.PointScalarClasses
import Canon.Lemmas.KTheory.UntwistedFactor
import Canon.Lemmas.FurtherProofs.PushForward.CoherentStates.RepresentationRing

/-!
# Push-forwards along maps of finite spaces

A map `m : A → B` of finite spaces is pushed forward along through an open embedding of `A × V` in
`B × V` over `m`.  If it is isotopic to the identity of `V` at each point of `A`, the ranks of a
class of `A` are added up over the points with the same image.  A group acting on the spaces does
not change the ranks, and a further representation that is a point gives a sign.

## Main results

* `KTheory.CompactOperatorBundle.IsThomImage.pushOpen_pointClass`: the push-forward of a point.
* `KTheory.CompactOperatorBundle.restrictK0_pushOpen`: a change of group commutes with extension
  by zero.
* `KTheory.CompactOperatorBundle.rankAt_of_isThomImage_pushOpen`: the ranks of a push-forward.
-/

noncomputable section

open Topology Set

namespace KTheory

/-- For a trivial group every continuous map is equivariant. -/
def EquivariantMap.ofContinuousMap {K Y Z : Type*} [Group K] [Subsingleton K] [TopologicalSpace Y]
    [MulAction K Y] [TopologicalSpace Z] [MulAction K Z] (f : C(Y, Z)) : EquivariantMap K Y Z :=
  ⟨f, fun g y => by rw [Subsingleton.elim g 1, one_smul, one_smul]⟩

/-- The ranks of a class under a map of algebras and a change of group. -/
theorem equivariantK0.rankHom_restrictMap {G K R R' : Type*} [Group G] [TopologicalSpace G]
    [Group K] [TopologicalSpace K] [Semiring R] [Algebra ℂ R] [Semiring R'] [Algebra ℂ R']
    {σ : G →* (R →ₐ[ℂ] R)} {σ' : K →* (R' →ₐ[ℂ] R')} {φ : K →* G} {f : R →ₐ[ℂ] R'}
    (hf : ∀ k r, f (σ (φ k) r) = σ' k (f r)) (hφ : Continuous φ) (t : R' →ₐ[ℂ] ℂ)
    (x : equivariantK0 σ) :
    equivariantK0.rankHom t (restrictMap hf hφ x) = equivariantK0.rankHom (t.comp f) x := by
  refine DFunLike.congr_fun (AlgAction.k0_hom_ext (φ := (rankHom t).comp (restrictMap hf hφ))
    (ψ := rankHom (t.comp f)) fun C => ?_) x
  rw [AddMonoidHom.comp_apply, restrictMap_of, rankHom_of, rankHom_of]
  simp [mapIdempotent, Matrix.trace]
  rfl

namespace CompactOperatorBundle

open EquivariantMap

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

section push

variable {G X Y Z V H P : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  [TopologicalSpace Z] [T2Space Z] [MulAction G Z] [ContinuousSMul G Z]
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [T2Space V] [MulAction G V]
  [ContinuousSMul G V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G X H P}
  {a : EquivariantMap G Y X} {b : EquivariantMap G Z X} {k : EquivariantMap G Y Z} {q : V → ℝ}
  {S : SpinorModule G V q}

/-- Thom images are carried along open embeddings over the base of the twisting. -/
theorem IsThomImage.pushOpen (hab : ∀ y, b.1 (k.1 y) = a.1 y) (hk : IsOpenEmbedding k.1)
    {x : equivariantK0 (τ.pullback a).action}
    {z : equivariantK0 (τ.pullback (compFst (V := V) a)).action} (h : τ.IsThomImage a S x z) :
    τ.IsThomImage b S (τ.pushOpen a b k hab hk x)
      (τ.pushOpen (compFst a) (compFst b)
        (prodMap k (⟨.id V, fun _ _ => rfl⟩ : EquivariantMap G V V)) (fun y => hab y.1)
        (hk.prodMap .id) z) :=
  h.push (τ.isBundleMap_frameMap a b k hab) hk (τ.isBundleMap_frameMap (compFst a) (compFst b)
    (prodMap k (⟨.id V, fun _ _ => rfl⟩ : EquivariantMap G V V)) fun y => hab y.1) fun _ => rfl

end push

section sheets

variable {K X A B V P : Type*} [Group K] [TopologicalSpace K] [Subsingleton K]
  [TopologicalSpace X] [MulAction K X] [ContinuousSMul K X]
  [TopologicalSpace A] [DiscreteTopology A] [Finite A] [MulAction K A] [ContinuousSMul K A]
  [TopologicalSpace B] [DiscreteTopology B] [Finite B] [MulAction K B] [ContinuousSMul K B]
  [TopologicalSpace P] [MulAction K P] {τ : CompactOperatorBundle K X ℂ P}
  {a : EquivariantMap K A X} {b : EquivariantMap K B X}

variable (τ a) in
/-- The class of a point is pushed forward from the point. -/
theorem pushOpen_pointClass (i : A) {x : X} (hx : a.1 i = x)
    (hi : IsOpenEmbedding (ofContinuousMap (K := K) (.const Unit i)).1) :
    τ.pushOpen (ofContinuousMap (.const Unit x)) a (ofContinuousMap (.const Unit i)) (fun _ => hx)
      hi ((τ.pullback (ofContinuousMap (.const Unit x))).pointClass ()) =
        (τ.pullback a).pointClass i :=
  QuantisationTheory.SurfaceCorrespondence.pushOpen_indicatorClass _ _ _ _ _ _ (by
    ext
    simp [ofContinuousMap])

variable [IsTopologicalGroup K] [CompactSpace K] [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [T2Space V] [MulAction K V] [ContinuousSMul K V] {q : V → ℝ} {S : SpinorModule K V q}
  {J : EquivariantMap K (A × V) (B × V)} (hJ : ∀ y, (compFst b).1 (J.1 y) = (compFst a).1 y)
  (hJo : IsOpenEmbedding J.1)

/-- **The push-forward of a point**: if the embedding is isotopic to the identity there, the Thom
image of the class of a point is carried to that of its image. -/
theorem IsThomImage.pushOpen_pointClass {i : A} {l : B} (hil : b.1 l = a.1 i)
    {φ : Icc (0 : ℝ) 1 → V → V} (hφ : IsOpenEmbedding fun y : V × Icc (0 : ℝ) 1 => (φ y.2 y.1, y.2))
    (hφt : ∀ t, IsOpenEmbedding (φ t)) (h₀ : ∀ v, φ 0 v = v) (h₁ : ∀ v, J.1 (i, v) = (l, φ 1 v))
    {z : equivariantK0 (τ.pullback (compFst (V := V) a)).action}
    (hz : τ.IsThomImage a S ((τ.pullback a).pointClass i) z) :
    τ.IsThomImage b S ((τ.pullback b).pointClass l)
      (τ.pushOpen (compFst a) (compFst b) J hJ hJo z) := by
  have hi : IsOpenEmbedding (ofContinuousMap (K := K) (.const Unit i)).1 :=
    .of_continuous_injective_isOpenMap (map_continuous _) (Function.injective_of_subsingleton _)
      fun _ _ => isOpen_discrete _
  have hl : IsOpenEmbedding (ofContinuousMap (K := K) (.const Unit l)).1 :=
    .of_continuous_injective_isOpenMap (map_continuous _) (Function.injective_of_subsingleton _)
      fun _ _ => isOpen_discrete _
  let c : EquivariantMap K Unit X := ofContinuousMap (.const Unit (a.1 i))
  let x : (τ.pullback c).twistedK := ⟨(τ.pullback c).pointClass (), augmentation_pointClass _ _⟩
  have hx := τ.isThomImage_thomHom c S x
  have hxi := hx.pushOpen (b := a) (fun _ => rfl) hi
  have hxl := hx.pushOpen (b := b) (fun _ => hil) hl
  rw [τ.pushOpen_pointClass a i rfl hi] at hxi
  rw [τ.pushOpen_pointClass b l hil hl] at hxl
  rw [hz.unique hxi]
  let L : Icc (0 : ℝ) 1 → EquivariantMap K (Unit × V) (B × V) := fun t =>
    ofContinuousMap ⟨fun y => (l, φ t y.2), by have := (hφt t).continuous; fun_prop⟩
  have hLo : ∀ t, IsOpenEmbedding (L t).1 := fun t => hl.prodMap (hφt t)
  have hLb : ∀ t y, (compFst b).1 ((L t).1 y) = (compFst (V := V) c).1 y := fun _ _ => hil
  have h := τ.pushOpen_eq_of_isotopy (compFst (V := V) c) (compFst b) L hLb hLo
    ((Homeomorph.prodAssoc B V _).symm.isOpenEmbedding.comp
      ((hl.prodMap hφ).comp (Homeomorph.prodAssoc Unit V _).isOpenEmbedding))
    (τ.thomHom c S x).2 0 1
  have e := (τ.pushOpen_pushOpen (compFst (V := V) c) (compFst a) (compFst b)
    (prodMap (ofContinuousMap (.const Unit i)) (⟨.id V, fun _ _ => rfl⟩ : EquivariantMap K V V)) J
      (fun _ => rfl) hJ (hi.prodMap .id) hJo (L 1) (fun y => (h₁ y.2).symm) (hLb 1) (hLo 1)
        (τ.thomHom c S x).1).trans
      (h.symm.trans (τ.pushOpen_congr _ _ (j' := prodMap
        (ofContinuousMap (.const Unit l)) (⟨.id V, fun _ _ => rfl⟩ : EquivariantMap K V V))
          (fun y => congrArg (Prod.mk l) (h₀ y.2)) _ (fun _ => hil) _ (hl.prodMap .id) _))
  exact e ▸ hxl

/-- The ranks of a push-forward along a map of finite spaces, without symmetry. -/
theorem rankAt_of_isThomImage_of_subsingleton [Fintype A] [DecidableEq B] {m : A → B}
    (hm : ∀ i, b.1 (m i) = a.1 i) {φ : A → Icc (0 : ℝ) 1 → V → V}
    (hφ : ∀ i, IsOpenEmbedding fun y : V × Icc (0 : ℝ) 1 => (φ i y.2 y.1, y.2))
    (hφt : ∀ i t, IsOpenEmbedding (φ i t)) (h₀ : ∀ i v, φ i 0 v = v)
    (h₁ : ∀ i v, J.1 (i, v) = (m i, φ i 1 v)) {x : equivariantK0 (τ.pullback a).action}
    {z : equivariantK0 (τ.pullback (compFst (V := V) a)).action} (hx : τ.IsThomImage a S x z)
    {y : equivariantK0 (τ.pullback b).action}
    (hy : τ.IsThomImage b S y (τ.pushOpen (compFst a) (compFst b) J hJ hJo z)) {r : A → ℂ}
    (hr : ∀ p : τ.PullbackFrames a, (τ.pullback a).rankAt p x = r p.1.1)
    (p : τ.PullbackFrames b) : (τ.pullback b).rankAt p y = ∑ i with m i = p.1.1, r i := by
  have hn : ∀ i, ∃ n : ℤ, r i = n := fun i => by
    obtain ⟨p, rfl⟩ := (τ.pullback a).surjective_proj i
    obtain ⟨n, h⟩ := exists_int_rankAt _ x p
    exact ⟨n, (hr p).symm.trans h⟩
  choose n hn using hn
  let u : A → (τ.pullback a).twistedK := fun i =>
    ⟨(τ.pullback a).pointClass i, augmentation_pointClass _ _⟩
  let w : A → (τ.pullback b).twistedK := fun i =>
    ⟨(τ.pullback b).pointClass (m i), augmentation_pointClass _ _⟩
  have hu : x = (∑ i, n i • u i).1 := (eq_sum_pointClass _ hx.augmentation_left (n := n)
    fun p => (hr p).trans (hn _)).trans (by simp [u])
  have hz : z = ∑ i, n i • (τ.thomHom a S (u i)).1 := by
    rw [hu] at hx
    exact (hx.unique (τ.isThomImage_thomHom a S _)).trans (by simp)
  have hw : τ.pushOpen (compFst a) (compFst b) J hJ hJo z =
      (τ.thomHom b S (∑ i, n i • w i)).1 := by
    simp only [hz, map_sum, map_zsmul, AddSubgroup.val_finsetSum, AddSubgroup.coe_zsmul]
    exact Finset.sum_congr rfl fun i _ => congrArg (n i • ·)
      (((τ.isThomImage_thomHom a S (u i)).pushOpen_pointClass hJ hJo (hm i) (hφ i) (hφt i) (h₀ i)
        (h₁ i)).unique (τ.isThomImage_thomHom b S (w i)))
  have hyw := (τ.thomHom_bijective b S).1 (a₁ := ⟨y, hy.augmentation_left⟩) (a₂ := ∑ i, n i • w i)
    (Subtype.ext (((τ.isThomImage_thomHom b S ⟨y, hy.augmentation_left⟩).unique hy).trans hw))
  rw [show y = _ from congrArg Subtype.val hyw]
  simp only [w, map_sum, map_zsmul, AddSubgroup.val_finsetSum, AddSubgroup.coe_zsmul,
    rankAt_pointClass, hn, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (τ.pullback b).proj p = p.1.1 from rfl, zsmul_eq_mul, mul_ite, mul_one, mul_zero]
  simp only [eq_comm]

end sheets

section point

variable {K X Y W H P : Type*} [Group K] [TopologicalSpace K] [Subsingleton K]
  [TopologicalSpace X] [MulAction K X] [ContinuousSMul K X]
  [TopologicalSpace Y] [T2Space Y] [MulAction K Y] [ContinuousSMul K Y]
  [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [Subsingleton W] [MulAction K W]
  [ContinuousSMul K W]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction K P] {τ : CompactOperatorBundle K X H P}
  {f : EquivariantMap K Y X} {q : W → ℝ} {S : SpinorModule K W q}

/-- The Thom homomorphism of a point is the identity, up to the sign of the spinors. -/
theorem IsThomImage.pushOpen_fst (i : Fin (2 ^ S.m))
    (hfst : IsOpenEmbedding (fst : EquivariantMap K (Y × W) Y).1)
    {x : equivariantK0 (τ.pullback f).action}
    {z : equivariantK0 (τ.pullback (compFst (V := W) f)).action} (h : τ.IsThomImage f S x z) :
    τ.pushOpen (compFst (V := W) f) f (fst : EquivariantMap K (Y × W) Y) (fun _ => rfl) hfst z =
      (if S.even i then (1 : ℤ) else -1) • x := by
  have hv : ∀ g : K, g • (0 : W) = 0 := fun _ => Subsingleton.elim _ _
  have hc : Continuous (1 : K →* Matrix (Fin 1) (Fin 1) ℂ) := continuous_const
  have h₁ : (trivialTwisting K W ℂ).restrictPoint (0, Frame.one) hv S.thomClass =
      (if S.even i then (1 : ℤ) else -1) •
        idemClass 1 _ hc 1 IsIdempotentElem.one intertwines_one := by
    refine sub_eq_zero.1 (equivariantK0.eq_zero_of_rankHom (ι := Unit) (fun _ => AlgHom.id ℂ ℂ)
      ⟨fun _ _ h => congrFun h (), fun r => ⟨r (), rfl⟩⟩ fun _ => ?_)
    have ht : equivariantK0.rankHom (AlgHom.id ℂ ℂ)
        (idemClass (1 : K →* (ℂ →ₐ[ℂ] ℂ)) _ hc 1 IsIdempotentElem.one intertwines_one) = 1 := by
      rw [idemClass, equivariantK0.rankHom_of]
      change ((1 : Matrix (Fin 1) (Fin 1) ℂ).submatrix (Fintype.equivFin _).symm
        (Fintype.equivFin _).symm).trace = 1
      simp
    rw [map_sub, sub_eq_zero, map_zsmul, ht]
    refine (equivariantK0.rankHom_map _ _ _ _).trans
      ((S.rankAt_thomClass_of_subsingleton i (0, Frame.one)).trans ?_)
    split_ifs <;> simp
  have h₂ : τ.pushOpen (compFst (V := W) f) f (fst : EquivariantMap K (Y × W) Y) (fun _ => rfl)
      hfst z = τ.slicePull f hv z := by
    refine Eq.trans ?_ (restrictMap_id_eq_map _ _ (sectionUnitMap_action _
      ((τ.isBundleMapAlong_slice f hv).pullSections_translate (isProperMap_slice Y 0))) z).symm
    refine k0_map_congr (congrArg sectionUnitMap (NonUnitalAlgHom.ext fun s =>
      Subtype.ext (funext fun p => ?_))) _ _ _
    exact (τ.isOpenEmbedding_frameMap (compFst (V := W) f) f (fst : EquivariantMap K (Y × W) Y)
      (fun _ => rfl) hfst).injective.extend_apply s.1 0 ⟨((p.1.1, 0), p.1.2), p.2⟩
  rw [h₂, τ.slicePull_of_isProduct f hv h, h₁, map_zsmul, AddMonoidHom.smul_apply, repAct,
    FurtherProofs.CoherentStates.k0Product_idemClass_one_left]

end point

section restrict

variable {G K X Y Y' P : Type*} [Group G] [TopologicalSpace G] [Group K] [TopologicalSpace K]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [MulAction K X] [ContinuousSMul K X]
  [TopologicalSpace P] [MulAction G P] [MulAction K P]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  [TopologicalSpace Y'] [MulAction K Y'] [ContinuousSMul K Y']
  (τ : CompactOperatorBundle G X ℂ P) (ψ : K →* G) (hψ : Continuous ψ)
  (hX : ∀ (k : K) (x : X), k • x = ψ k • x) (hP : ∀ (k : K) (p : P), k • p = ψ k • p)
  {f : EquivariantMap G Y X} {f' : EquivariantMap K Y' X} {s : Y' → Y}

/-- The ranks of a restricted class. -/
theorem rankAt_restrictK0 (h : IsRestrictionAlong ψ f f' s)
    (x : equivariantK0 (τ.pullback f).action)
    (p : (τ.comapGroup ψ hψ hX hP).PullbackFrames f') :
    ((τ.comapGroup ψ hψ hX hP).pullback f').rankAt p (τ.restrictK0 ψ hψ hX hP h x) =
      (τ.pullback f).rankAt (τ.restrictFrame ψ hψ hX hP h p) x := by
  refine (equivariantK0.rankHom_restrictMap _ _ _ _).trans
    (DFunLike.congr_fun (congrArg equivariantK0.rankHom (AlgHom.ext fun r => ?_)) x)
  rw [AlgHom.comp_apply, valueAt_apply, valueAt_apply]
  simp [sectionUnitMap, Unitization.lift_apply, Unitization.algebraMap_eq_inl]
  rfl

/-- The map of the frames is a map of twistings along the homomorphism. -/
theorem isBundleMapAlong_restrictFrame (h : IsRestrictionAlong ψ f f' s) :
    IsBundleMapAlong ψ ((τ.comapGroup ψ hψ hX hP).pullback f') (τ.pullback f) s
      (τ.restrictFrame ψ hψ hX hP h) where
  continuous_map := ((h.isProperMap.continuous.comp (continuous_fst.comp
    continuous_subtype_val)).prodMk (continuous_snd.comp continuous_subtype_val)).subtype_mk _
  proj_map _ := rfl
  map_act _ _ := rfl
  map_smul k p := Subtype.ext (Prod.ext (h.map_smul k p.1.1) (hP k p.1.2))

variable {Z Z' : Type*} [IsTopologicalGroup G] [CompactSpace G] [IsTopologicalGroup K]
  [CompactSpace K] [TopologicalSpace Z] [T2Space Z] [MulAction G Z] [ContinuousSMul G Z]
  [TopologicalSpace Z'] [T2Space Z'] [MulAction K Z'] [ContinuousSMul K Z']
  {g : EquivariantMap G Z X} {g' : EquivariantMap K Z' X} {t : Z' → Z}

/-- A change of group commutes with extension by zero along a map over the preimage. -/
theorem restrictK0_pushOpen (h : IsRestrictionAlong ψ f f' s) (h' : IsRestrictionAlong ψ g g' t)
    {j : EquivariantMap G Y Z} {j' : EquivariantMap K Y' Z'} (hj : ∀ y, g.1 (j.1 y) = f.1 y)
    (hj' : ∀ y, g'.1 (j'.1 y) = f'.1 y) (hjo : IsOpenEmbedding j.1) (hjo' : IsOpenEmbedding j'.1)
    (hjs : ∀ y, t (j'.1 y) = j.1 (s y)) (hr : ∀ z, t z ∈ range j.1 → z ∈ range j'.1)
    (x : equivariantK0 (τ.pullback f).action) :
    τ.restrictK0 ψ hψ hX hP h' (τ.pushOpen f g j hj hjo x) =
      (τ.comapGroup ψ hψ hX hP).pushOpen f' g' j' hj' hjo' (τ.restrictK0 ψ hψ hX hP h x) :=
  (τ.isBundleMapAlong_restrictFrame ψ hψ hX hP h').pullClass_push h'.isProperMap hψ
    (τ.isBundleMapAlong_restrictFrame ψ hψ hX hP h) h.isProperMap
    (τ.isBundleMap_frameMap f g j hj) hjo
    ((τ.comapGroup ψ hψ hX hP).isBundleMap_frameMap f' g' j' hj') hjo'
    (fun p => Subtype.ext (Prod.ext (hjs p.1.1) rfl)) hr x

end restrict

section finite

variable {G X A B V W P : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace A] [DiscreteTopology A] [Fintype A] [MulAction G A] [ContinuousSMul G A]
  [TopologicalSpace B] [DiscreteTopology B] [Finite B] [MulAction G B] [ContinuousSMul G B]
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [T2Space V] [MulAction G V]
  [ContinuousSMul G V]
  [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [Subsingleton W] [MulAction G W]
  [ContinuousSMul G W]
  [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G X ℂ P}
  {a : EquivariantMap G A X} {b : EquivariantMap G B X} {q : V → ℝ} {S : SpinorModule G V q}
  {q' : W → ℝ} {S' : SpinorModule G W q'} (k : Fin (2 ^ S'.m)) [DecidableEq B] {m : A → B}
  (hm : ∀ i, b.1 (m i) = a.1 i) {J : EquivariantMap G (A × V) ((B × V) × W)}
  (hJ : ∀ y, b.1 (J.1 y).1.1 = a.1 y.1) (hJo : IsOpenEmbedding J.1)
  {φ : A → Icc (0 : ℝ) 1 → V → V}
  (hφ : ∀ i, IsOpenEmbedding fun y : V × Icc (0 : ℝ) 1 => (φ i y.2 y.1, y.2))
  (hφt : ∀ i t, IsOpenEmbedding (φ i t)) (h₀ : ∀ i v, φ i 0 v = v)
  (h₁ : ∀ i v, (J.1 (i, v)).1 = (m i, φ i 1 v)) {x : equivariantK0 (τ.pullback a).action}
  {z : equivariantK0 (τ.pullback (compFst (V := V) a)).action} (hx : τ.IsThomImage a S x z)
  {y : equivariantK0 (τ.pullback b).action}
  {w : equivariantK0 (τ.pullback (compFst (V := V) b)).action} (hy : τ.IsThomImage b S y w)
  (hw : τ.IsThomImage (compFst (V := V) b) S' w (τ.pushOpen (compFst (V := V) a)
    (compFst (V := W) (compFst (V := V) b)) J hJ hJo z))
  {r : A → ℂ} (hr : ∀ p : τ.PullbackFrames a, (τ.pullback a).rankAt p x = r p.1.1)
  (p : τ.PullbackFrames b)

include hm hφ hφt h₀ h₁ hx hy hw hr

/-- The ranks of a push-forward along a map of finite spaces, for the trivial group. -/
theorem rankAt_of_isThomImage_pushOpen_of_subsingleton [Subsingleton G] :
    (τ.pullback b).rankAt p y = (if S'.even k then 1 else -1) * ∑ i with m i = p.1.1, r i := by
  have : Unique W := uniqueOfSubsingleton 0
  let F : EquivariantMap G ((B × V) × W) (B × V) := fst
  have hF : IsOpenEmbedding F.1 := (Homeomorph.prodUnique (B × V) W).isOpenEmbedding
  have hJF : IsOpenEmbedding (compMap F J).1 := hF.comp hJo
  have e := (τ.pushOpen_pushOpen (compFst (V := V) a) (compFst (V := W) (compFst (V := V) b))
    (compFst (V := V) b) J F hJ (fun _ => rfl) hJo hF (compMap F J) (fun _ => rfl) hJ
      hJF z).symm.trans (hw.pushOpen_fst k hF)
  have h := rankAt_of_isThomImage_of_subsingleton hJ hJF hm hφ hφt h₀ h₁ hx
    (y := (if S'.even k then (1 : ℤ) else -1) • y) (e ▸ hy.zsmul_fst _) hr p
  rw [← h, map_zsmul]
  split_ifs <;> simp

/-- **The ranks of a push-forward along a map of finite spaces** are the sums of the ranks over the
points with the same image, up to the sign of spinors of a point. -/
theorem rankAt_of_isThomImage_pushOpen :
    (τ.pullback b).rankAt p y = (if S'.even k then 1 else -1) * ∑ i with m i = p.1.1, r i := by
  let K : Subgroup G := ⊥
  let ψ : K →* G := K.subtype
  have hψ : Continuous ψ := continuous_subtype_val
  have hX : ∀ (k : K) (x : X), k • x = ψ k • x := fun _ _ => rfl
  have hP : ∀ (k : K) (p : P), k • p = ψ k • p := fun _ _ => rfl
  have hV : ∀ (k : K) (v : V), k • v = ψ k • v := fun _ _ => rfl
  have hW : ∀ (k : K) (w : W), k • w = ψ k • w := fun _ _ => rfl
  let a' : EquivariantMap K A X := ⟨a.1, fun k => a.2 k⟩
  let b' : EquivariantMap K B X := ⟨b.1, fun k => b.2 k⟩
  let J' : EquivariantMap K (A × V) ((B × V) × W) := ⟨J.1, fun k => J.2 k⟩
  have ha : IsRestrictionAlong ψ a a' id := ⟨isProperMap_id, fun _ _ => rfl, fun _ => rfl⟩
  have hb : IsRestrictionAlong ψ b b' id := ⟨isProperMap_id, fun _ _ => rfl, fun _ => rfl⟩
  have hw' := hw.restrict hψ hX hP hW (hb.prod hV)
  rw [τ.restrictK0_pushOpen ψ hψ hX hP (ha.prod hV) ((hb.prod hV).prod hW) (j' := J') hJ hJ hJo hJo
    (fun _ => rfl) fun _ h => h] at hw'
  have h := rankAt_of_isThomImage_pushOpen_of_subsingleton (S' := S'.comap ψ hψ hW) k hm hJ hJo hφ
    hφt h₀ h₁ (hx.restrict hψ hX hP hV ha) (hy.restrict hψ hX hP hV hb) hw' (r := r)
      (fun p => (τ.rankAt_restrictK0 ψ hψ hX hP ha x p).trans (hr _)) ⟨p.1, p.2⟩
  exact (τ.rankAt_restrictK0 ψ hψ hX hP hb y ⟨p.1, p.2⟩).symm.trans h

end finite

end CompactOperatorBundle

end KTheory
