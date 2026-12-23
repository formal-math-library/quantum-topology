/-
Lemmas only: sheaves near a closed set that is surrounded by circles.
-/
import Canon.Lemmas.MicrolocalSheaf.Derived.StalkGerm
import Canon.Lemmas.MicrolocalSheaf.Strata.Sheaves
import Canon.Lemmas.Topology.Sheaves.LocalSystem.TransportMap
import Canon.Lemmas.Topology.Sheaves.LocalSystem.TransportNatural
import Canon.Lemmas.Topology.Sheaves.LocalSystem.TransportSections
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Algebra.Affine

/-!
# Sheaves near a closed set that is surrounded by circles

Let a subset `K` of a space be surrounded by circles that shrink to the points of `K`, as a knot is
by its meridians. Let `H` be a locally constant sheaf off `K`. The germs on `K` of the sections of
`H` near `K` form a locally constant sheaf `F` on `K`. Its stalk at a point is the part of a stalk
of `H` that is fixed by the circle, and transport along `K` is transport along the circles.

## Main definitions

* `Knot.ConormalSheaf.IsCollar`: circles that shrink to the points of `K`.
* `Knot.ConormalSheaf.IsOuterGerm`: the germs on `K`, transported to the outer circle.

## Main results

* `Knot.ConormalSheaf.IsCollar.isLocallyConstant`
* `Knot.ConormalSheaf.IsCollar.exists_isOuterGerm`
* `Knot.ConormalSheaf.IsCollar.map_outerGerm_eq`: transport along `K`.
* `Knot.ConormalSheaf.IsOuterGerm.naturality`
-/

universe u

open CategoryTheory TopologicalSpace Opposite Topology TopCat.Sheaf TopCat.Sheaf.Microlocal
  MicrolocalSheaf

noncomputable section

/-- A vector that is fixed by an element of a group is fixed by its powers. -/
theorem Representation.apply_zpow_eq_self {k G V : Type*} [CommSemiring k] [Group G]
    [AddCommMonoid V] [Module k V] (ρ : Representation k G V) {g : G} {v : V} (h : ρ g v = v)
    (n : ℤ) : ρ (g ^ n) v = v := by
  have h' : ρ g⁻¹ v = v := by
    conv_lhs => rw [← h]
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  induction n with
  | zero => simp
  | succ n ih => rw [zpow_add_one, map_mul, Module.End.mul_apply, h, ih]
  | pred n ih => rw [zpow_sub_one, map_mul, Module.End.mul_apply, h', ih]

namespace Knot.ConormalSheaf

/-- The segment between two radii. -/
def radialPath (s t : Set.Ioc (0 : ℝ) 1) : Path s t where
  toFun θ := ⟨AffineMap.lineMap (s : ℝ) t (θ : ℝ),
    (convex_Ioc (0 : ℝ) 1).lineMap_mem s.2 t.2 θ.2⟩
  continuous_toFun := by fun_prop
  source' := by ext; simp
  target' := by ext; simp

theorem radialPath_le {s t r : Set.Ioc (0 : ℝ) 1} (hs : s ≤ r) (ht : t ≤ r) (θ : unitInterval) :
    radialPath s t θ ≤ r :=
  (convex_Iic (r : ℝ)).lineMap_mem (show (s : ℝ) ∈ Set.Iic (r : ℝ) from hs) ht θ.2

instance : SimplyConnectedSpace (Set.Ioc (0 : ℝ) 1) :=
  have := (convex_Ioc (0 : ℝ) 1).contractibleSpace ⟨1, by norm_num⟩
  inferInstance

/-- The loop that runs once around the circle. -/
def circleLoop (w : Circle) : Path w w where
  toFun t := w * Circle.exp (2 * Real.pi * t)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

section Transport

variable {k : Type u} [Field k] {X : TopCat.{u}} {H : TopCat.Sheaf (ModuleCat.{u} k) X}
  (T : H.Transport) {Y : Type*} [TopologicalSpace Y] (S : C(Y × Set.Ioc (0 : ℝ) 1, X))

theorem map_eq_map {y y' : Y} {s t : Set.Ioc (0 : ℝ) 1} {γ γ' : Path y y'} (h : γ.Homotopic γ')
    (c c' : Path s t) : T.map (.mk ((γ.prod c).map S.continuous)) =
      T.map (.mk ((γ'.prod c').map S.continuous)) := by
  obtain ⟨e⟩ := h
  obtain ⟨e'⟩ := SimplyConnectedSpace.paths_homotopic c c'
  exact congrArg T.map (Path.Homotopic.Quotient.eq.2
    (Path.Homotopic.map ⟨Path.Homotopic.prodHomotopy e e'⟩ S))

/-- Transport along a path at a fixed radius commutes with the change of the radius. -/
theorem map_radial_comm {y y' : Y} (γ : Path y y') (s t : Set.Ioc (0 : ℝ) 1)
    (a : H.presheaf.stalk (S (y, s))) :
    T.map (.mk ((γ.prod (Path.refl t)).map S.continuous))
        (T.map (.mk (((Path.refl y).prod (radialPath s t)).map S.continuous)) a) =
      T.map (.mk (((Path.refl y').prod (radialPath s t)).map S.continuous))
        (T.map (.mk ((γ.prod (Path.refl s)).map S.continuous)) a) := by
  simp only [← LinearMap.comp_apply, ← T.map_trans, ← Path.Homotopic.Quotient.mk_trans,
    ← Path.map_trans, Path.trans_prod_eq_prod_trans]
  exact LinearMap.congr_fun (map_eq_map T S ((Path.Homotopic.refl_trans γ).trans
    (Path.Homotopic.trans_refl γ).symm) _ _) a

/-- The changes of the radius compose. -/
theorem map_radial_trans (y : Y) (r s t : Set.Ioc (0 : ℝ) 1) (a : H.presheaf.stalk (S (y, r))) :
    T.map (.mk (((Path.refl y).prod (radialPath s t)).map S.continuous))
        (T.map (.mk (((Path.refl y).prod (radialPath r s)).map S.continuous)) a) =
      T.map (.mk (((Path.refl y).prod (radialPath r t)).map S.continuous)) a := by
  simp only [← LinearMap.comp_apply, ← T.map_trans, ← Path.Homotopic.Quotient.mk_trans,
    ← Path.map_trans, Path.trans_prod_eq_prod_trans]
  exact LinearMap.congr_fun (map_eq_map T S (Path.Homotopic.refl_trans _) _ _) a

/-- The change of the radius can be undone. -/
theorem map_radial_self (y : Y) (s t : Set.Ioc (0 : ℝ) 1) (a : H.presheaf.stalk (S (y, t))) :
    T.map (.mk (((Path.refl y).prod (radialPath s t)).map S.continuous))
        (T.map (.mk (((Path.refl y).prod (radialPath t s)).map S.continuous)) a) = a := by
  rw [map_radial_trans]
  exact (LinearMap.congr_fun (map_eq_map T S (.refl _) _ (Path.refl t)) a).trans
    (LinearMap.congr_fun (T.map_refl (S (y, t))) a)

end Transport

section Collar

variable {k : Type u} [Field k] {M : TopCat.{u}} {K : Set M}
  (S : C((K × Circle) × Set.Ioc (0 : ℝ) 1, ↥Kᶜ))

/-- The circle of radius `s` around a point `x` of `K`, run once from the point `w`. -/
abbrev circleAround (x : K) (w : Circle) (s : Set.Ioc (0 : ℝ) 1) :
    Path (S ((x, w), s)) (S ((x, w), s)) :=
  (((Path.refl x).prod (circleLoop w)).prod (Path.refl s)).map S.continuous

/-- A neighbourhood `N` of a part of `K`: off `K` it is path connected, it contains the circles of
radius at most `r` around its points on `K`, and its loops are powers of these circles. -/
structure IsCylinder (N : Opens M) (r : Set.Ioc (0 : ℝ) 1) : Prop where
  isPathConnected : IsPathConnected {y : ↥Kᶜ | y.1 ∈ N}
  mem : ∀ x : K, x.1 ∈ N → ∀ w, ∀ s ≤ r, (S ((x, w), s)).1 ∈ N
  loop : ∀ x : K, x.1 ∈ N → ∀ w, ∀ s ≤ r, ∀ γ : Path (S ((x, w), s)) (S ((x, w), s)),
    (∀ t, (γ t).1 ∈ N) → ∃ n : ℤ, FundamentalGroup.fromPath (.mk γ) =
      FundamentalGroup.fromPath (.mk (circleAround S x w s)) ^ n

/-- Circles around the points of `K` that shrink to these points. -/
def IsCollar : Prop :=
  ∀ (x : K) (W : Opens M), x.1 ∈ W → ∃ N r, IsCylinder S N r ∧ N ≤ W ∧ x.1 ∈ N

/-- The points of an open set off `K`. -/
abbrev offPart (N : Opens M) : Opens (TopCat.of ↥Kᶜ) := (Opens.map (subspaceInclusion Kᶜ)).obj N

/-- The points of an open set on `K`. -/
abbrev onPart (N : Opens M) : Opens (TopCat.of K) := (Opens.map (subspaceInclusion K)).obj N

variable {S} {N : Opens M} {r : Set.Ioc (0 : ℝ) 1}
  {H : TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of ↥Kᶜ)}
  {F : TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of K)}

/-- The germs of sections near `K` are invariant under the small circles. -/
theorem IsCylinder.map_ring_germ (hN : IsCylinder S N r) (T : H.Transport)
    (σ : H.presheaf.obj (op (offPart (K := K) N))) {x : K} (hx : x.1 ∈ N) (w : Circle)
    {s : Set.Ioc (0 : ℝ) 1} (hs : s ≤ r) :
    T.map (.mk (circleAround S x w s))
      ((H.presheaf.germ (offPart N) (S ((x, w), s)) (hN.mem x hx w s hs)).hom σ) =
        (H.presheaf.germ (offPart N) (S ((x, w), s)) (hN.mem x hx w s hs)).hom σ :=
  T.map_germ _ σ _ _ _ fun θ => hN.mem x hx (w * Circle.exp (2 * Real.pi * θ)) s hs

/-- Sections over a cylinder. -/
theorem IsCylinder.exists_germ_eq [LocallyPathConnectedSpace ↥Kᶜ] (hN : IsCylinder S N r)
    (hH : H.IsLocallyConstant) (T : H.Transport) {x : K} (hx : x.1 ∈ N) (w : Circle)
    {s : Set.Ioc (0 : ℝ) 1} (hs : s ≤ r) {a : H.presheaf.stalk (S ((x, w), s))}
    (ha : T.map (.mk (circleAround S x w s)) a = a) :
    ∃ σ : H.presheaf.obj (op (offPart N)),
      (H.presheaf.germ (offPart N) (S ((x, w), s)) (hN.mem x hx w s hs)).hom σ = a := by
  refine (Transport.exists_germ_eq (X := TopCat.of ↥Kᶜ) T hH hN.isPathConnected _
    fun γ hγ => ?_).exists
  obtain ⟨n, hn⟩ := hN.loop x hx w s hs γ hγ
  have h1 := (T.monodromy (S ((x, w), s))).apply_zpow_eq_self
    (g := FundamentalGroup.fromPath (.mk (circleAround S x w s))) (v := a) ha n
  rw [← hn] at h1
  exact h1

variable (α : (pushforward (ModuleCat.{u} k) (subspaceInclusion Kᶜ)).obj H ⟶
    (pushforward (ModuleCat.{u} k) (subspaceInclusion K)).obj F)

variable {α}

theorem exists_germ_eq_germ {x : K}
    (hα : Function.Injective (stalkTranspose (subspaceInclusion K) α.hom x)) {W W' : Opens M}
    (hx : x.1 ∈ W) (hx' : x.1 ∈ W') (σ : H.presheaf.obj (op (offPart (K := K) W)))
    (σ' : H.presheaf.obj (op (offPart (K := K) W')))
    (e : (F.presheaf.germ (onPart W) x hx).hom ((α.hom.app (op W)).hom σ) =
      (F.presheaf.germ (onPart W') x hx').hom ((α.hom.app (op W')).hom σ')) :
    ∃ N : Opens M, x.1 ∈ N ∧ N ≤ W ⊓ W' ∧ ∀ (y : ↥Kᶜ) (_ : y.1 ∈ N) (h : y.1 ∈ W) (h' : y.1 ∈ W'),
      (H.presheaf.germ (offPart W) y h).hom σ = (H.presheaf.germ (offPart W') y h').hom σ' := by
  let P := ((pushforward (ModuleCat.{u} k) (subspaceInclusion Kᶜ)).obj H).presheaf
  have e₁ := ConcreteCategory.congr_hom (germ_stalkTranspose α.hom x W hx) σ
  have e₂ := ConcreteCategory.congr_hom (germ_stalkTranspose α.hom x W' hx') σ'
  obtain ⟨N, hN, i, i', h⟩ := P.germ_eq x.1 hx hx' σ σ' (hα (e₁.trans (e.trans e₂.symm)))
  refine ⟨N, hN, le_inf i.le i'.le, fun y hy hW hW' => ?_⟩
  have h₁ := H.presheaf.germ_res_apply ((Opens.map (subspaceInclusion Kᶜ)).map i) y hy σ
  have h₂ := H.presheaf.germ_res_apply ((Opens.map (subspaceInclusion Kᶜ)).map i') y hy σ'
  exact h₁.symm.trans ((congrArg (H.presheaf.germ (offPart N) y hy) h).trans h₂)

/-- The germs of a section along a radius. -/
theorem map_radial_germ (T : H.Transport) {W : Opens M}
    (σ : H.presheaf.obj (op (offPart (K := K) W))) {x : K} {w : Circle}
    {r s t : Set.Ioc (0 : ℝ) 1} (hs : s ≤ r) (ht : t ≤ r) (h : ∀ q ≤ r, (S ((x, w), q)).1 ∈ W) :
    T.map (.mk (((Path.refl (x, w)).prod (radialPath s t)).map S.continuous))
      ((H.presheaf.germ (offPart W) (S ((x, w), s)) (h s hs)).hom σ) =
        (H.presheaf.germ (offPart W) (S ((x, w), t)) (h t ht)).hom σ :=
  T.map_germ _ σ _ _ _ fun θ => h _ (radialPath_le hs ht θ)

/-- Two sections off `K` have the same germ on `K` if and only if they agree on a small circle. -/
theorem germ_trace_eq_iff (hS : IsCollar S) (T : H.Transport) {x : K}
    (hα : Function.Injective (stalkTranspose (subspaceInclusion K) α.hom x)) {W W' : Opens M}
    (hx : x.1 ∈ W) (hx' : x.1 ∈ W') (σ : H.presheaf.obj (op (offPart (K := K) W)))
    (σ' : H.presheaf.obj (op (offPart (K := K) W'))) {w : Circle} {t : Set.Ioc (0 : ℝ) 1}
    (hW : ∀ s ≤ t, (S ((x, w), s)).1 ∈ W) (hW' : ∀ s ≤ t, (S ((x, w), s)).1 ∈ W') :
    (F.presheaf.germ (onPart W) x hx).hom ((α.hom.app (op W)).hom σ) =
        (F.presheaf.germ (onPart W') x hx').hom ((α.hom.app (op W')).hom σ') ↔
      (H.presheaf.germ (offPart W) (S ((x, w), t)) (hW t le_rfl)).hom σ =
        (H.presheaf.germ (offPart W') (S ((x, w), t)) (hW' t le_rfl)).hom σ' := by
  constructor
  · intro e
    obtain ⟨N, hN, -, h⟩ := exists_germ_eq_germ hα hx hx' σ σ' e
    obtain ⟨N₁, r, hc, hN₁, hx₁⟩ := hS x N hN
    have hm := min_le_left t r
    have h₁ := h _ (hN₁ (hc.mem x hx₁ w _ (min_le_right t r))) (hW _ hm) (hW' _ hm)
    exact (map_radial_germ T σ hm le_rfl hW).symm.trans ((congrArg _ h₁).trans
      (map_radial_germ T σ' hm le_rfl hW'))
  · intro e
    obtain ⟨N, r, hc, hN, hxN⟩ := hS x (W ⊓ W') ⟨hx, hx'⟩
    have hm := min_le_left t r
    have h₁ := (map_radial_germ T σ le_rfl hm hW).symm.trans ((congrArg _ e).trans
      (map_radial_germ T σ' le_rfl hm hW'))
    let i : N ⟶ W := homOfLE (hN.trans inf_le_left)
    let i' : N ⟶ W' := homOfLE (hN.trans inf_le_right)
    have hy := hc.mem x hxN w _ (min_le_right t r)
    have h₂ : H.presheaf.map ((Opens.map (subspaceInclusion Kᶜ)).map i).op σ =
        H.presheaf.map ((Opens.map (subspaceInclusion Kᶜ)).map i').op σ' := by
      refine T.germ_injective (W := offPart N) hc.isPathConnected hy ?_
      exact (H.presheaf.germ_res_apply ((Opens.map (subspaceInclusion Kᶜ)).map i) _ hy σ).trans
        (h₁.trans
          (H.presheaf.germ_res_apply ((Opens.map (subspaceInclusion Kᶜ)).map i') _ hy σ').symm)
    have h₃ (V : Opens M) (i : N ⟶ V) (τ : H.presheaf.obj (op (offPart (K := K) V)))
        (hV : x.1 ∈ V) : (F.presheaf.germ (onPart V) x hV).hom ((α.hom.app (op V)).hom τ) =
          (F.presheaf.germ (onPart N) x hxN).hom ((α.hom.app (op N)).hom
            (H.presheaf.map ((Opens.map (subspaceInclusion Kᶜ)).map i).op τ)) := by
      have e₁ := ConcreteCategory.congr_hom (α.hom.naturality i.op) τ
      exact (F.presheaf.germ_res_apply ((Opens.map (subspaceInclusion K)).map i) x hxN _).symm.trans
        (congrArg (F.presheaf.germ (onPart N) x hxN).hom e₁.symm)
    exact (h₃ W i σ hx).trans ((congrArg (fun τ => (F.presheaf.germ (onPart N) x hxN).hom
      ((α.hom.app (op N)).hom τ)) h₂).trans (h₃ W' i' σ' hx').symm)

/-- Every germ on `K` comes from a section off `K`. -/
theorem exists_germ_trace_eq {x : K}
    (hα : Function.Surjective (stalkTranspose (subspaceInclusion K) α.hom x))
    (e : F.presheaf.stalk x) : ∃ (W : Opens M) (hx : x.1 ∈ W) (σ : H.presheaf.obj (op (offPart W))),
      (F.presheaf.germ (onPart W) x hx).hom ((α.hom.app (op W)).hom σ) = e := by
  obtain ⟨p, rfl⟩ := hα e
  obtain ⟨W, hx, σ, rfl⟩ := ((pushforward (ModuleCat.{u} k)
    (subspaceInclusion Kᶜ)).obj H).presheaf.exists_germ_eq p
  exact ⟨W, hx, σ, (ConcreteCategory.congr_hom (germ_stalkTranspose α.hom x W hx) σ).symm⟩

/-- The sections over a cylinder are the germs at each point of `K` in it. -/
theorem IsCylinder.bijective_germ_trace [LocallyPathConnectedSpace ↥Kᶜ]
    (hN : IsCylinder S N r) (hS : IsCollar S) (hH : H.IsLocallyConstant) (T : H.Transport) {x : K}
    (hα : Function.Bijective (stalkTranspose (subspaceInclusion K) α.hom x)) (hx : x.1 ∈ N) :
    Function.Bijective fun σ : H.presheaf.obj (op (offPart (K := K) N)) =>
      (F.presheaf.germ (onPart N) x hx).hom ((α.hom.app (op N)).hom σ) := by
  refine ⟨fun σ σ' e => ?_, fun e => ?_⟩
  · have h := hN.mem x hx 1
    exact T.germ_injective (W := offPart N) hN.isPathConnected (h r le_rfl)
      ((germ_trace_eq_iff hS T hα.1 hx hx σ σ' h h).1 e)
  · obtain ⟨W, hxW, σ', rfl⟩ := exists_germ_trace_eq hα.2 e
    obtain ⟨N₁, r₁, hc, hN₁, hx₁⟩ := hS x (W ⊓ N) ⟨hxW, hx⟩
    have hm := min_le_left r r₁
    have h₁ (w : Circle) (s : Set.Ioc (0 : ℝ) 1) (hs : s ≤ min r r₁) : (S ((x, w), s)).1 ∈ W :=
      (hN₁ (hc.mem x hx₁ w s (hs.trans (min_le_right r r₁)))).1
    obtain ⟨σ, hσ⟩ := hN.exists_germ_eq hH T hx 1 hm
      (a := (H.presheaf.germ (offPart W) (S ((x, 1), min r r₁)) (h₁ 1 _ le_rfl)).hom σ')
      (T.map_germ _ σ' _ _ _ fun θ => h₁ _ _ le_rfl)
    exact ⟨σ, (germ_trace_eq_iff hS T hα.1 hx hxW σ σ' (fun s hs => hN.mem x hx 1 s (hs.trans hm))
      (h₁ 1)).2 hσ⟩

/-- **The sheaf of the germs on `K` is locally constant.** -/
theorem IsCollar.isLocallyConstant [LocallyPathConnectedSpace ↥Kᶜ] (hS : IsCollar S)
    (hH : H.IsLocallyConstant)
    (hα : ∀ x, Function.Bijective (stalkTranspose (subspaceInclusion K) α.hom x)) :
    F.IsLocallyConstant := by
  intro x
  obtain ⟨T⟩ := hH.nonempty_transport
  obtain ⟨N, r, hN, -, hx⟩ := hS x ⊤ trivial
  refine ⟨onPart N, hx, isConstant_of_frame ⟨H.presheaf.obj (op (offPart N)), α.hom.app (op N),
    fun y hy => (ConcreteCategory.isIso_iff_bijective _).2 ?_⟩⟩
  exact hN.bijective_germ_trace hS hH T (hα y) hy

variable (α) in
/-- The map `e` transports the germs on `K` at `x` to the point `w` of the circle of radius `q`
around `x`. -/
def IsOuterGerm (T : H.Transport) {x : K} {w : Circle} {q : Set.Ioc (0 : ℝ) 1}
    (e : F.presheaf.stalk x →ₗ[k] H.presheaf.stalk (S ((x, w), q))) : Prop :=
  ∀ (W : Opens M) (hx : x.1 ∈ W) (σ : H.presheaf.obj (op (offPart (K := K) W)))
    (t : Set.Ioc (0 : ℝ) 1) (h : ∀ s ≤ t, (S ((x, w), s)).1 ∈ W),
    e ((F.presheaf.germ (onPart W) x hx).hom ((α.hom.app (op W)).hom σ)) =
      T.map (.mk (((Path.refl (x, w)).prod (radialPath t q)).map S.continuous))
        ((H.presheaf.germ (offPart W) (S ((x, w), t)) (h t le_rfl)).hom σ)

/-- **The germs on `K` are the part of the outer stalk that is fixed by the circle.** -/
theorem IsCollar.exists_isOuterGerm [LocallyPathConnectedSpace ↥Kᶜ] (hS : IsCollar S)
    (hH : H.IsLocallyConstant) (T : H.Transport) (x : K)
    (hα : Function.Bijective (stalkTranspose (subspaceInclusion K) α.hom x)) (w : Circle)
    (q : Set.Ioc (0 : ℝ) 1) :
    ∃ e : F.presheaf.stalk x →ₗ[k] H.presheaf.stalk (S ((x, w), q)), IsOuterGerm α T e ∧
      Function.Injective e ∧ ∀ a, a ∈ Set.range e ↔ T.map (.mk (circleAround S x w q)) a = a := by
  obtain ⟨N, r, hN, -, hx⟩ := hS x ⊤ trivial
  have hr := hN.mem x hx w
  let L : H.presheaf.obj (op (offPart (K := K) N)) ≃ₗ[k] F.presheaf.stalk x :=
    LinearEquiv.ofBijective ((F.presheaf.germ (onPart N) x hx).hom ∘ₗ (α.hom.app (op N)).hom)
      (hN.bijective_germ_trace hS hH T hα hx)
  let g : H.presheaf.obj (op (offPart (K := K) N)) →ₗ[k] H.presheaf.stalk (S ((x, w), r)) :=
    (H.presheaf.germ (offPart N) (S ((x, w), r)) (hr r le_rfl)).hom
  let τ := T.map (.mk (((Path.refl (x, w)).prod (radialPath r q)).map S.continuous))
  refine ⟨τ ∘ₗ g ∘ₗ L.symm.toLinearMap, fun W hxW σ t h => ?_, ?_, fun a => ⟨?_, fun ha => ?_⟩⟩
  · let σ₀ := L.symm ((F.presheaf.germ (onPart W) x hxW).hom ((α.hom.app (op W)).hom σ))
    have hm := min_le_left t r
    have hm' := min_le_right t r
    have h₁ := (germ_trace_eq_iff hS T hα.1 hx hxW σ₀ σ (fun s hs => hr s (hs.trans hm'))
      fun s hs => h s (hs.trans hm)).1 (L.apply_symm_apply _)
    have h₂ := map_radial_germ T σ₀ hm' le_rfl hr
    have h₃ := map_radial_germ T σ hm le_rfl h
    exact (congrArg τ h₂).symm.trans ((map_radial_trans T S (x, w) _ r q _).trans
      ((congrArg _ h₁).trans ((map_radial_trans T S (x, w) _ t q _).symm.trans (congrArg _ h₃))))
  · exact (T.injective_map _).comp ((T.germ_injective (W := offPart N) hN.isPathConnected
      (hr r le_rfl)).comp L.symm.injective)
  · rintro ⟨b, rfl⟩
    exact (map_radial_comm T S _ r q _).trans
      (congrArg τ (hN.map_ring_germ T (L.symm b) hx w le_rfl))
  · obtain ⟨σ, hσ⟩ := hN.exists_germ_eq hH T hx w le_rfl ((map_radial_comm T S _ q r a).trans
      (congrArg (T.map (.mk (((Path.refl (x, w)).prod (radialPath q r)).map S.continuous))) ha))
    exact ⟨L σ, (congrArg (fun σ => τ (g σ)) (L.symm_apply_apply σ)).trans
      ((congrArg τ hσ).trans (map_radial_self T S (x, w) r q a))⟩

section

variable [LocallyPathConnectedSpace ↥Kᶜ] (hS : IsCollar S) (hH : H.IsLocallyConstant)
  (T : H.Transport) (hα : ∀ x, Function.Bijective (stalkTranspose (subspaceInclusion K) α.hom x))
  (w : Circle) (q : Set.Ioc (0 : ℝ) 1) (x : K)

/-- The map that transports the germs on `K` at `x` to the point `w` of the circle of radius `q`
around `x`. -/
def IsCollar.outerGerm : F.presheaf.stalk x →ₗ[k] H.presheaf.stalk (S ((x, w), q)) :=
  (hS.exists_isOuterGerm hH T x (hα x) w q).choose

theorem IsCollar.isOuterGerm_outerGerm : IsOuterGerm α T (hS.outerGerm hH T hα w q x) :=
  (hS.exists_isOuterGerm hH T x (hα x) w q).choose_spec.1

theorem IsCollar.injective_outerGerm : Function.Injective (hS.outerGerm hH T hα w q x) :=
  (hS.exists_isOuterGerm hH T x (hα x) w q).choose_spec.2.1

theorem IsCollar.mem_range_outerGerm_iff {a : H.presheaf.stalk (S ((x, w), q))} :
    a ∈ Set.range (hS.outerGerm hH T hα w q x) ↔ T.map (.mk (circleAround S x w q)) a = a :=
  (hS.exists_isOuterGerm hH T x (hα x) w q).choose_spec.2.2 a

end

/-- **Transport along `K` is transport along the outer circles.** -/
theorem IsCollar.map_outerGerm_eq (hS : IsCollar S)
    (hα : ∀ x, Function.Surjective (stalkTranspose (subspaceInclusion K) α.hom x)) (T : H.Transport)
    (T' : F.Transport) {w : Circle} {q : Set.Ioc (0 : ℝ) 1}
    {e : ∀ x : K, F.presheaf.stalk x →ₗ[k] H.presheaf.stalk (S ((x, w), q))}
    (he : ∀ x, IsOuterGerm α T (e x)) {x y : K} (γ : Path x y) (a : F.presheaf.stalk x) :
    T.map (.mk (((γ.prod (Path.refl w)).prod (Path.refl q)).map S.continuous)) (e x a) =
      e y (T'.map (.mk γ) a) := by
  let f : C(K, ↥Kᶜ) := ⟨fun x => S ((x, w), q), by fun_prop⟩
  refine T'.map_map_eq (X := TopCat.of K) (Y := TopCat.of ↥Kᶜ) T f e (fun U s x hx => ?_) γ a
  obtain ⟨W, hxW, σ, hσ⟩ := exists_germ_trace_eq (hα x) ((F.presheaf.germ U x hx).hom s)
  obtain ⟨N, r, hN, hNW, hxN⟩ := hS x W hxW
  obtain ⟨O, hO, i, i', h⟩ := F.presheaf.germ_eq x hx hxW s _ hσ.symm
  have hO' (y : K) (hy : y ∈ O) (hyU : y ∈ U) (hyW : y.1 ∈ W) : (F.presheaf.germ U y hyU).hom s =
      (F.presheaf.germ (onPart W) y hyW).hom ((α.hom.app (op W)).hom σ) :=
    (F.presheaf.germ_res_apply i y hy s).symm.trans
      ((congrArg (F.presheaf.germ O y hy) h).trans (F.presheaf.germ_res_apply i' y hy _))
  let V : Opens (TopCat.of K) := O ⊓ onPart N
  refine ⟨V, V.isOpen.mem_nhds ⟨hO, hxN⟩, fun y hy γ hγ => ?_⟩
  have hyO : y ∈ V := by simpa using hγ 1
  have hr (z : K) (hz : z.1 ∈ N) (s : Set.Ioc (0 : ℝ) 1) (hs : s ≤ r) : (S ((z, w), s)).1 ∈ W :=
    hNW (hN.mem z hz w s hs)
  rw [hO' x hO hx hxW, hO' y hyO.1 hy (hNW hyO.2), he x W hxW σ r (hr x hxN),
    he y W (hNW hyO.2) σ r (hr y hyO.2)]
  refine (map_radial_comm T S (γ.prod (Path.refl w)) r q _).trans (congrArg _ ?_)
  exact T.map_germ _ σ _ _ _ fun θ => hr _ (hγ θ).2 r le_rfl

/-- The transport of the germs on `K` to the outer circles is natural. -/
theorem IsOuterGerm.naturality {H' : TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of ↥Kᶜ)}
    {F' : TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of K)}
    {α' : (pushforward (ModuleCat.{u} k) (subspaceInclusion Kᶜ)).obj H' ⟶
      (pushforward (ModuleCat.{u} k) (subspaceInclusion K)).obj F'} {T : H.Transport}
    {T' : H'.Transport} {x : K} {w : Circle} {q : Set.Ioc (0 : ℝ) 1}
    {e : F.presheaf.stalk x →ₗ[k] H.presheaf.stalk (S ((x, w), q))} (he : IsOuterGerm α T e)
    {e' : F'.presheaf.stalk x →ₗ[k] H'.presheaf.stalk (S ((x, w), q))} (he' : IsOuterGerm α' T' e')
    (hS : IsCollar S) (hα : Function.Surjective (stalkTranspose (subspaceInclusion K) α.hom x))
    (hH : H.IsLocallyConstant) {φ : H ⟶ H'} {ψ : F ⟶ F'}
    (hφ : α ≫ (pushforward (ModuleCat.{u} k) (subspaceInclusion K)).map ψ =
      (pushforward (ModuleCat.{u} k) (subspaceInclusion Kᶜ)).map φ ≫ α') (a : F.presheaf.stalk x) :
    e' (((TopCat.Presheaf.stalkFunctor _ x).map ψ.hom).hom a) =
      ((TopCat.Presheaf.stalkFunctor _ (S ((x, w), q))).map φ.hom).hom (e a) := by
  obtain ⟨W, hxW, σ, rfl⟩ := exists_germ_trace_eq hα a
  obtain ⟨N, r, hN, hNW, hxN⟩ := hS x W hxW
  have hr (s : Set.Ioc (0 : ℝ) 1) (hs : s ≤ r) : (S ((x, w), s)).1 ∈ W :=
    hNW (hN.mem x hxN w s hs)
  have h₁ := TopCat.Presheaf.stalkFunctor_map_germ_apply (onPart W) x hxW ψ.hom
    ((α.hom.app (op W)).hom σ)
  have h₂ := ConcreteCategory.congr_hom (congrArg (fun f => f.hom.app (op W)) hφ) σ
  have h₃ := TopCat.Presheaf.stalkFunctor_map_germ_apply (offPart W) (S ((x, w), r)) (hr r le_rfl)
    φ.hom σ
  rw [he W hxW σ r hr]
  refine ((congrArg e' (h₁.trans (congrArg (F'.presheaf.germ (onPart W) x hxW).hom h₂))).trans
    (he' W hxW _ r hr)).trans ?_
  exact (congrArg _ h₃.symm).trans (T.map_stalkMap T' hH φ _ _)

end Collar

end Knot.ConormalSheaf
