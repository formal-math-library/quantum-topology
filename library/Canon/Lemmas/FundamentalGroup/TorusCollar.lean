/-
A collar over the torus and an automorphism of its fundamental group that moves a peripheral
class.
-/
import Canon.Lemmas.FundamentalGroup.GreatCircle
import Canon.Lemmas.FundamentalGroup.Heisenberg
import Canon.Lemmas.FundamentalGroup.PantsCircle
import Canon.Lemmas.FundamentalGroup.PeripheralIso

/-!
# A collar over the torus

Let `T² = S¹ × S¹` be the torus.  The *collar* is the open subset of `T² × [0, 1]` that consists
of `T² × [0, 1)` and of the open annulus `{u | 0 < re u} × S¹` at the level `1`.  It is a
non-compact 3-manifold whose boundary has two components, the bottom torus `T² × {0}` and the
top annulus.  Both are incompressible: the bottom carries the whole fundamental group `ℤ²` of
the collar, and the top carries the classes of the loops that do not wind around the first
circle.

The self-map `((u, v), t) ↦ ((v, u), t / 2)` of the collar is a homotopy equivalence, and the
automorphism of the fundamental group that it induces exchanges the two winding numbers.  It
sends the class of the top annulus to a class that no boundary component gives, since every
boundary component contains a loop that winds once around the second circle.

## Main definitions and results

* `TorusCollar.collar`: the collar.
* `TorusCollar.mem_boundary_collar_iff`: its boundary consists of the levels `0` and `1`.
* `TorusCollar.winding`: the winding number of a class of loops along a map to the circle.
* `TorusCollar.exists_mulEquiv_winding`: an automorphism of the fundamental group of the collar
  that exchanges the winding numbers around the two circles.
* `TorusCollar.not_bijOn_image_map_of_winding`: an automorphism that turns the winding number
  around the first circle into the winding number around the second does not map the peripheral
  structure of the collar bijectively onto itself.
-/

open Topology unitInterval

namespace TorusCollar

open FundamentalGroup

/-- The collar over the torus `T²`: the open subset of `T² × [0, 1]` that consists of
`T² × [0, 1)` and of the points `((u, v), 1)` with `0 < re u`. -/
def collar : Set ((Circle × Circle) × I) := {p | p.2 = 1 → 0 < (p.1.1 : ℂ).re}

/-- The collar is open in `T² × [0, 1]`. -/
theorem isOpen_collar : IsOpen collar := by
  have h : collar = ({b : Circle × Circle | (b.1 : ℂ).re ≤ 0} ×ˢ {1})ᶜ := by
    ext p
    simp only [collar, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_prod, Set.mem_singleton_iff,
      not_and]
    constructor
    · intro h hle h1
      exact absurd (h h1) (not_lt.2 hle)
    · intro h h1
      by_contra hn
      exact h (not_lt.1 hn) h1
  rw [h]
  exact ((isClosed_le (by fun_prop) continuous_const).prod isClosed_singleton).isOpen_compl

/-- The boundary of the collar consists of its points at the levels `0` and `1`. -/
theorem mem_boundary_collar_iff (p : collar) :
    p ∈ TopManifold.boundary 3 collar ↔
      (p : (Circle × Circle) × I).2 = 0 ∨ (p : (Circle × Circle) × I).2 = 1 := by
  rw [TopManifold.boundary_subtype_of_isOpen isOpen_collar, Set.mem_preimage,
    TopManifold.boundary_torus_prod_unitInterval]
  rfl

/-- The first circle coordinate `((u, v), t) ↦ u` of the collar. -/
noncomputable def fstCircle : C(collar, Circle) :=
  (ContinuousMap.fst.comp ContinuousMap.fst).comp ⟨Subtype.val, continuous_subtype_val⟩

/-- The second circle coordinate `((u, v), t) ↦ v` of the collar. -/
noncomputable def sndCircle : C(collar, Circle) :=
  (ContinuousMap.snd.comp ContinuousMap.fst).comp ⟨Subtype.val, continuous_subtype_val⟩

section Winding

variable {X : Type*} [TopologicalSpace X]

/-- The winding number of a class `g` of loops of `X` along a map `c` from `X` to the circle: the
integer that corresponds to the class of the image loops in the circle. -/
noncomputable def winding (c : C(X, Circle)) (x : X) (g : FundamentalGroup X x) :
    Multiplicative ℤ :=
  Circle.fundamentalGroupEquiv (c x) (map c x g)

/-- The winding number does not change under a change of base point. -/
theorem winding_transport (c : C(X, Circle)) {x y : X} (δ : Path x y) (g : FundamentalGroup X x) :
    winding c y (fundamentalGroupMulEquivOfPath δ g) = winding c x g := by
  unfold winding
  rw [map_fundamentalGroupMulEquivOfPath, Circle.fundamentalGroupEquiv_mulEquivOfPath]

/-- The winding number does not change under conjugation. -/
theorem winding_conj (c : C(X, Circle)) {x : X} (h g : FundamentalGroup X x) :
    winding c x (MulAut.conj h g) = winding c x g := by
  unfold winding
  rw [MulAut.conj_apply, map_mul, map_mul, map_mul, map_mul, map_inv, map_inv, mul_comm,
    inv_mul_cancel_left]

end Winding

/-- In the unit interval, `c t = 1` forces `t = 1`. -/
theorem eq_one_of_mul_eq_one {c t : I} (h : c * t = 1) : t = 1 := by
  have h1 : (c : ℝ) * (t : ℝ) = 1 := by
    have := congrArg Subtype.val h
    simpa using this
  apply Subtype.ext
  show (t : ℝ) = 1
  nlinarith [c.2.1, c.2.2, t.2.1, t.2.2]

/-- Scaling the interval coordinate of the collar: `(c, ((u, v), t)) ↦ ((u, v), c t)`. -/
def scale : C(I × collar, collar) where
  toFun q := ⟨((q.2 : (Circle × Circle) × I).1, q.1 * (q.2 : (Circle × Circle) × I).2),
    fun h => q.2.2 (eq_one_of_mul_eq_one h)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    fun_prop

/-- The point of the bottom torus with circle coordinates `b`. -/
def bottom (b : Circle × Circle) : collar := ⟨(b, 0), fun h => absurd h zero_ne_one⟩

/-- The map `b ↦ (b, 0)` onto the bottom torus is continuous. -/
theorem continuous_bottom : Continuous bottom :=
  Continuous.subtype_mk (by fun_prop) _

/-- Every point of the collar is joined to the point of the bottom torus under it. -/
theorem joined_bottom (p : collar) : Joined p (bottom (p : (Circle × Circle) × I).1) := by
  refine ⟨⟨⟨fun s => scale (σ s, p), by fun_prop⟩, ?_, ?_⟩⟩
  · apply Subtype.ext
    show ((p : (Circle × Circle) × I).1, σ 0 * (p : (Circle × Circle) × I).2) = p
    rw [unitInterval.symm_zero, one_mul]
  · apply Subtype.ext
    show ((p : (Circle × Circle) × I).1, σ 1 * (p : (Circle × Circle) × I).2) = _
    rw [unitInterval.symm_one, zero_mul]
    rfl

/-- The collar is path connected. -/
instance pathConnectedSpace_collar : PathConnectedSpace collar := by
  refine ⟨⟨bottom (1, 1)⟩, fun p q => ?_⟩
  have hb : ∀ b b' : Circle × Circle, Joined (bottom b) (bottom b') := fun b b' =>
    ⟨(PathConnectedSpace.somePath b b').map continuous_bottom⟩
  exact ((joined_bottom p).trans (hb _ _)).trans (joined_bottom q).symm

/-- The midpoint of the unit interval. -/
noncomputable def half : I := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The self-map `((u, v), t) ↦ ((v, u), t / 2)` of the collar, which exchanges the two circle
coordinates and pushes the collar into `T² × [0, 1/2]`. -/
noncomputable def flip : C(collar, collar) where
  toFun p := ⟨(((p : (Circle × Circle) × I).1.2, (p : (Circle × Circle) × I).1.1),
      half * (p : (Circle × Circle) × I).2), fun h => by
    have h1 := congrArg Subtype.val h
    have h2 := (p : (Circle × Circle) × I).2.2.2
    simp only [half, Set.Icc.coe_mul, Set.Icc.coe_one] at h1
    linarith⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    fun_prop

/-- The scaling factor `s ↦ (1 + 3 s) / 4` from `1/4` to `1`. -/
noncomputable def quarter : C(I, I) where
  toFun s := ⟨(1 + 3 * (s : ℝ)) / 4, by
    have := s.2.1
    positivity, by
    have := s.2.2
    linarith⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    fun_prop

/-- Applying the self-map `flip` twice is homotopic to the identity of the collar, through the
maps `((u, v), t) ↦ ((u, v), (1 + 3 s) t / 4)`. -/
noncomputable def flipHomotopy : ContinuousMap.Homotopy (flip.comp flip) (ContinuousMap.id collar) where
  toFun q := scale (quarter q.1, q.2)
  continuous_toFun := by fun_prop
  map_zero_left p := by
    apply Subtype.ext
    refine Prod.ext rfl ?_
    apply Subtype.ext
    show ((quarter 0 : I) : ℝ) * ((p : (Circle × Circle) × I).2 : ℝ) =
      ((half : I) : ℝ) * (((half : I) : ℝ) * ((p : (Circle × Circle) × I).2 : ℝ))
    simp only [quarter, half, ContinuousMap.coe_mk, Set.Icc.coe_zero]
    ring
  map_one_left p := by
    apply Subtype.ext
    refine Prod.ext rfl ?_
    apply Subtype.ext
    show ((quarter 1 : I) : ℝ) * ((p : (Circle × Circle) × I).2 : ℝ) =
      ((p : (Circle × Circle) × I).2 : ℝ)
    simp only [quarter, ContinuousMap.coe_mk, Set.Icc.coe_one]
    ring

/-- The self-map `flip` of the collar is a homotopy equivalence, inverse to itself up to
homotopy. -/
noncomputable def flipEquiv : ContinuousMap.HomotopyEquiv collar collar :=
  ⟨flip, flip, ⟨flipHomotopy⟩, ⟨flipHomotopy⟩⟩

/-- There is an automorphism of the fundamental group of the collar that exchanges the winding
numbers around the two circles: the one induced by the homotopy equivalence `flip`, brought back
to the base point along a path. -/
theorem exists_mulEquiv_winding (x : collar) :
    ∃ φ : FundamentalGroup collar x ≃* FundamentalGroup collar x, ∀ g,
      winding sndCircle x (φ g) = winding fstCircle x g ∧
        winding fstCircle x (φ g) = winding sndCircle x g := by
  let e : FundamentalGroup collar x ≃* FundamentalGroup collar (flip x) :=
    mulEquivOfHomotopyEquiv flipEquiv x
  have he : ∀ g, e g = map flip x g := fun g => by
    induction g using Quotient.inductionOn with
    | _ γ => rfl
  let δ : Path (flip x) x := PathConnectedSpace.somePath _ _
  refine ⟨e.trans (fundamentalGroupMulEquivOfPath δ), fun g => ⟨?_, ?_⟩⟩
  · show winding sndCircle x (fundamentalGroupMulEquivOfPath δ (e g)) = _
    rw [winding_transport, he]
    show Circle.fundamentalGroupEquiv _ (map sndCircle (flip x) (map flip x g)) = _
    rw [← map_comp_apply]
    rfl
  · show winding fstCircle x (fundamentalGroupMulEquivOfPath δ (e g)) = _
    rw [winding_transport, he]
    show Circle.fundamentalGroupEquiv _ (map fstCircle (flip x) (map flip x g)) = _
    rw [← map_comp_apply]
    rfl

/-- The base point of the top annulus. -/
noncomputable abbrev top : collar := ⟨((1, 1), 1), fun _ => by simp⟩

/-- The base point of the top annulus is a boundary point. -/
theorem top_mem_boundary : top ∈ TopManifold.boundary 3 collar :=
  (mem_boundary_collar_iff top).2 (Or.inr rfl)

/-- A path in the boundary of the collar that starts on the top annulus stays at the level
`1`. -/
theorem snd_eq_one_of_path {a : TopManifold.boundary 3 collar}
    (l : Path (⟨top, top_mem_boundary⟩ : TopManifold.boundary 3 collar) a) (s : I) :
    ((l s : collar) : (Circle × Circle) × I).2 = 1 := by
  have hval : ∀ s, ((l s : collar) : (Circle × Circle) × I).2 = 0 ∨
      ((l s : collar) : (Circle × Circle) × I).2 = 1 := fun s =>
    (mem_boundary_collar_iff _).1 (l s).2
  have hcont : Continuous fun s => 1 - ((((l s : collar) : (Circle × Circle) × I).2 : I) : ℝ) :=
    continuous_const.sub (continuous_subtype_val.comp (continuous_snd.comp
      (continuous_subtype_val.comp (continuous_subtype_val.comp l.continuous))))
  have h := HeisenbergNilmanifold.eq_zero_of_continuous_of_int hcont (by rw [l.source]; simp)
    (fun s => by
      rcases hval s with h | h
      · exact ⟨1, by rw [h]; simp⟩
      · exact ⟨0, by rw [h]; simp⟩) s
  exact Subtype.ext (sub_eq_zero.1 h).symm

/-- A loop in the boundary of the collar based on the top annulus does not wind around the first
circle. -/
theorem winding_fstCircle_of_boundary_top
    (l : FundamentalGroup (TopManifold.boundary 3 collar) ⟨top, top_mem_boundary⟩) :
    winding fstCircle top (map ⟨Subtype.val, continuous_subtype_val⟩
      (⟨top, top_mem_boundary⟩ : TopManifold.boundary 3 collar) l) = 1 := by
  induction l using Quotient.inductionOn with
  | _ l' =>
    refine Circle.fundamentalGroupEquiv_eq_one_of_re_pos
      ((l'.map continuous_subtype_val).map fstCircle.continuous) 1 (fun s => ?_)
    have h : 0 < ((fstCircle (l' s : collar) : Circle) : ℂ).re :=
      (l' s).1.2 (snd_eq_one_of_path l' s)
    simpa using h

/-- The subgroup carried by the boundary at the base point of the top annulus, along any path,
consists of classes that do not wind around the first circle. -/
theorem winding_fstCircle_of_mem_top {x : collar} (γ : Path (top : collar) x)
    {k : FundamentalGroup collar x}
    (hk : k ∈ peripheralSubgroupB (TopManifold.boundary 3 collar) ⟨top, top_mem_boundary⟩ γ) :
    winding fstCircle x k = 1 := by
  obtain ⟨l, rfl⟩ := mem_peripheralSubgroup_iff.1 hk
  rw [winding_transport]
  exact winding_fstCircle_of_boundary_top l

/-- Through every boundary point of the collar there is a loop of the boundary that winds once
around the second circle. -/
theorem exists_boundary_loop (a : TopManifold.boundary 3 collar) :
    ∃ l : FundamentalGroup (TopManifold.boundary 3 collar) a,
      winding sndCircle (a : collar) (map ⟨Subtype.val, continuous_subtype_val⟩ a l) =
        Multiplicative.ofAdd 1 := by
  obtain ⟨⟨⟨⟨u, v⟩, t⟩, hp⟩, ha⟩ := a
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective v
  have hlevel := (mem_boundary_collar_iff _).1 ha
  let l : Path (⟨⟨((u, Circle.exp θ), t), hp⟩, ha⟩ : TopManifold.boundary 3 collar)
      ⟨⟨((u, Circle.exp θ), t), hp⟩, ha⟩ :=
    { toFun := fun s => ⟨⟨((u, Circle.loop θ 1 s), t), hp⟩, (mem_boundary_collar_iff _).2 hlevel⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        fun_prop
      source' := by simp
      target' := by simp }
  exact ⟨fromPath (Path.Homotopic.Quotient.mk l), Circle.fundamentalGroupEquiv_loop θ 1⟩

/-- Every subgroup in a class of the peripheral structure of the collar contains a class of loops
that winds once around the second circle. -/
theorem exists_mem_winding_sndCircle {x : collar} {S : Set (Subgroup (FundamentalGroup collar x))}
    (hS : S ∈ peripheralStructureB 3 collar x) {K : Subgroup (FundamentalGroup collar x)}
    (hK : K ∈ S) : ∃ g ∈ K, winding sndCircle x g = Multiplicative.ofAdd 1 := by
  obtain ⟨a, γ, rfl⟩ := hS
  obtain ⟨h, rfl⟩ := hK
  obtain ⟨l, hl⟩ := exists_boundary_loop a
  refine ⟨MulAut.conj h (fundamentalGroupMulEquivOfPath γ
    (map ⟨Subtype.val, continuous_subtype_val⟩ a l)),
    ⟨_, mem_peripheralSubgroup_iff.2 ⟨l, rfl⟩, rfl⟩, ?_⟩
  rw [winding_conj, winding_transport, hl]

/-- An automorphism of the fundamental group of the collar that turns the winding number around
the first circle into the winding number around the second does not map the peripheral structure
of the collar bijectively onto itself: the image of the class of the top annulus consists of
subgroups without loops that wind around the second circle, and no boundary component gives such
a class. -/
theorem not_bijOn_image_map_of_winding (x : collar)
    (φ : FundamentalGroup collar x ≃* FundamentalGroup collar x)
    (hφ : ∀ g, winding sndCircle x (φ g) = winding fstCircle x g) :
    ¬ Set.BijOn (Set.image (Subgroup.map φ.toMonoidHom)) (peripheralStructureB 3 collar x)
      (peripheralStructureB 3 collar x) := by
  intro hbij
  let a₁ : TopManifold.boundary 3 collar := ⟨top, top_mem_boundary⟩
  let γ : Path (a₁ : collar) x := PathConnectedSpace.somePath _ _
  set K₁ := peripheralSubgroupB (TopManifold.boundary 3 collar) a₁ γ with hK₁
  have hS₁ : {K | ∃ g : FundamentalGroup collar x, K = K₁.map (MulAut.conj g).toMonoidHom} ∈
      peripheralStructureB 3 collar x := ⟨a₁, γ, rfl⟩
  have hK₁S : K₁ ∈ {K | ∃ g : FundamentalGroup collar x,
      K = K₁.map (MulAut.conj g).toMonoidHom} :=
    ⟨1, by rw [map_one]; exact (Subgroup.map_id K₁).symm⟩
  obtain ⟨g, hg, hw⟩ := exists_mem_winding_sndCircle (hbij.mapsTo hS₁) ⟨K₁, hK₁S, rfl⟩
  obtain ⟨k, hk, rfl⟩ := hg
  have h1 : winding fstCircle x k = 1 := winding_fstCircle_of_mem_top γ hk
  have h2 : winding sndCircle x (φ.toMonoidHom k) = 1 := (hφ k).trans h1
  rw [h2] at hw
  exact absurd (congrArg Multiplicative.toAdd hw) (by decide)

end TorusCollar
