/-
Developments of a foliated three-manifold.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.TiltedPath
import Mathlib.Topology.Homotopy.Lifting

/-!
# Developments

A *development* of a co-oriented foliation of a three-manifold `Y` is a Hausdorff space over `Y`
that looks like a part of the universal cover made of whole leaves, if the leaves of the universal
cover are simply connected and separate it: it is a local homeomorphism onto an open part of `Y`
along which the paths in leaves lift, loops in leaves lift to loops only if they bound in their
leaf, and there is a global height.

## Main definitions

* `liftEnd p e d`: the end of the lift of the path `d` from the point `e`.
* `IsDevelopment F S p`: the map `p` is a development of the foliation `F`.
* `IsFan F S q h κ`: the map `q` is the development that consists of the universal covers of the
  leaves through the points of a curve.
* `NullLoopsClosed F`: the loops that bound in their leaves form a closed set.
-/

open Set Filter Topology Topology.Pseudogroup
open scoped unitInterval

noncomputable section

namespace FurtherProofs.GraphManifold

universe u

/-! ### Ends of lifts -/

section Lift

variable {E Y A : Type*} [TopologicalSpace E] [TopologicalSpace Y] [TopologicalSpace A] {p : E → Y}

open Classical in
/-- The end of the lift of the path `d` along `p` from the point `e`, if there is one. -/
def liftEnd (p : E → Y) (e : E) (d : C(I, Y)) : E :=
  if h : ∃ c : C(I, E), c 0 = e ∧ ∀ t, p (c t) = d t then h.choose 1 else e

variable [T2Space E] (hp : IsLocalHomeomorph p)
include hp

theorem liftEnd_eq {c : C(I, E)} {d : C(I, Y)} (h : ∀ t, p (c t) = d t) :
    liftEnd p (c 0) d = c 1 := by
  have hc : ∃ c' : C(I, E), c' 0 = c 0 ∧ ∀ t, p (c' t) = d t := ⟨c, rfl, h⟩
  rw [liftEnd, dif_pos hc]
  exact congrFun ((T2Space.isSeparatedMap p).eq_of_comp_eq hp.isLocallyInjective
    hc.choose.continuous c.continuous
    (funext fun t => (hc.choose_spec.2 t).trans (h t).symm) 0 hc.choose_spec.1) 1

/-- The path `d`, run backwards. -/
def backwards (d : C(I, Y)) : C(I, Y) :=
  d.comp ⟨σ, unitInterval.continuous_symm⟩

omit [T2Space E] [TopologicalSpace E] hp in
theorem backwards_backwards (d : C(I, Y)) : backwards (backwards d) = d := by
  ext t
  simp [backwards]

theorem liftEnd_backwards {c : C(I, E)} {d : C(I, Y)} (h : ∀ t, p (c t) = d t) :
    liftEnd p (c 1) (backwards d) = c 0 := by
  simpa [backwards] using liftEnd_eq hp (c := c.comp ⟨σ, unitInterval.continuous_symm⟩)
    (d := backwards d) fun t => h (σ t)

/-- The ends of lifts depend continuously on the first points and on the paths. -/
theorem continuous_liftEnd {e : A → E} (he : Continuous e) {d : A → C(I, Y)}
    (hd : Continuous fun z : A × I => d z.1 z.2)
    (h : ∀ a, ∃ c : C(I, E), c 0 = e a ∧ ∀ t, p (c t) = d a t) :
    Continuous fun a => liftEnd p (e a) (d a) := by
  choose c h0 hc using h
  have := hp.continuous_lift (T2Space.isSeparatedMap p)
    ⟨fun z : I × A => d z.2 z.1, hd.comp continuous_swap⟩ (g := fun z => c z.2 z.1)
    (funext fun z => hc z.2 z.1) (by simpa [h0] using he) fun a => (c a).continuous
  convert this.comp (Continuous.prodMk_right 1) using 2 with a
  rw [← h0 a]
  exact liftEnd_eq hp (hc a)

end Lift

/-! ### Developments -/

variable {Y : Type u} [TopologicalSpace Y] {F : CodimensionFoliation 3 1 Y}
  {S : Set (HeightChart Y)} {E : Type*} [TopologicalSpace E] {p : E → Y}

/-- The map `p` is a *development* of the foliation `F`. -/
structure IsDevelopment (F : CodimensionFoliation 3 1 Y) (S : Set (HeightChart Y))
    (p : E → Y) : Prop where
  isLocalHomeomorph : IsLocalHomeomorph p
  exists_lift : ∀ (e : E) (d : C(I, Y)), d 0 = p e → IsLeafMap F d →
    ∃ c : C(I, E), c 0 = e ∧ ∀ t, p (c t) = d t
  isLeafHomotopic : ∀ (e : E) (c : Path e e), IsLeafMap F (fun t => p (c t)) →
    IsLeafHomotopic F (c.map isLocalHomeomorph.continuous) (.refl (p e))
  exists_isHeightAt : ∃ a : E → ℝ, ∀ e, IsHeightAt S p a e

/-- The path `d` lifts to a path in a leaf from `x` to the point of the same height on the curve
`κ`. -/
def IsSpoke (F : CodimensionFoliation 3 1 Y) (q : E → Y) (h : E → ℝ) (κ : ℝ → E) (x : E)
    (d : C(I, Y)) : Prop :=
  IsLeafMap F d ∧ ∃ c : C(I, E), c 0 = x ∧ c 1 = κ (h x) ∧ ∀ t, q (c t) = d t

/-- The space `E` over `Y` is the *fan* of a curve: the union of the universal covers of the leaves
through the points of the curve `κ`, with the parameter `h` of the curve as height. -/
structure IsFan (F : CodimensionFoliation 3 1 Y) (S : Set (HeightChart Y)) (q : E → Y) (h : E → ℝ)
    (κ : ℝ → E) : Prop where
  isDevelopment : IsDevelopment F S q
  isHeightAt : ∀ x, IsHeightAt S q h x
  continuous_height : Continuous h
  continuous_axis : Continuous κ
  height_axis : ∀ v, h (κ v) = v
  exists_spokes : ∀ x, ∃ U : Set E, U ∈ 𝓝 x ∧ ∃ d : U → C(I, Y),
    Continuous (fun z : U × I => d z.1 z.2) ∧ ∀ x : U, IsSpoke F q h κ (x : E) (d x)

/-- The loops that bound in their leaves form a closed set of the loops in leaves. -/
def NullLoopsClosed (F : CodimensionFoliation 3 1 Y) : Prop :=
  ∀ (a : ℕ → Y) (b : Y) (d : ∀ n, Path (a n) (a n)) (e : Path b b),
    (∀ n, IsLeafHomotopic F (d n) (.refl _)) →
      Tendsto (fun n => (d n : C(I, Y))) atTop (𝓝 (e : C(I, Y))) → IsLeafMap F e →
        IsLeafHomotopic F e (.refl b)

variable {a b c : Y}

/-- Paths in a leaf are homotopic in it if they form a loop that bounds. -/
theorem isLeafHomotopic_of_trans_symm {d e : Path a b} (hd : IsLeafMap F d) (he : IsLeafMap F e)
    (h : IsLeafHomotopic F (d.trans e.symm) (.refl a)) : IsLeafHomotopic F d e := by
  rw [Leafwise.isLeafHomotopic_iff hd he]
  have h' := (Leafwise.isLeafHomotopic_iff (hd.trans he.symm) (.refl F a)).1 h
  rw [Leafwise.path_trans hd he.symm] at h'
  rw [← Path.Homotopic.Quotient.eq] at h' ⊢
  rw [Path.Homotopic.Quotient.mk_trans, show Leafwise.path e.symm he.symm =
    (Leafwise.path e he).symm from rfl, Path.Homotopic.Quotient.mk_symm] at h'
  rw [← Path.Homotopic.Quotient.trans_refl (.mk (Leafwise.path d hd)),
    ← Path.Homotopic.Quotient.symm_trans (.mk (Leafwise.path e he)),
    ← Path.Homotopic.Quotient.trans_assoc, h']
  exact Path.Homotopic.Quotient.refl_trans _

/-- A map into a leaf can be composed with continuous maps. -/
theorem IsLeafMap.comp {Z W : Type*} [TopologicalSpace Z] [TopologicalSpace W] {f : Z → Y}
    (hf : IsLeafMap F f) {g : W → Z} (hg : Continuous g) : IsLeafMap F fun w => f (g w) :=
  fun w φ hφ hw => hg.continuousAt.eventually (hf (g w) φ hφ hw)

/-- Paths that are homotopic in a leaf are so when run backwards. -/
theorem IsLeafHomotopic.symm₂ {d e : Path a b} (hd : IsLeafMap F d) (he : IsLeafMap F e)
    (h : IsLeafHomotopic F d e) : IsLeafHomotopic F d.symm e.symm :=
  (Leafwise.isLeafHomotopic_iff hd.symm he.symm).2 ((Leafwise.isLeafHomotopic_iff hd he).1 h).symm₂

namespace IsDevelopment

variable [T2Space E] (hp : IsDevelopment F S p)
include hp

/-- A path in a leaf, lifted to a development. -/
theorem exists_liftEnd {e : E} {d : C(I, Y)} (h : d 0 = p e) (hd : IsLeafMap F d) :
    ∃ c : C(I, E), c 0 = e ∧ c 1 = liftEnd p e d ∧ ∀ t, p (c t) = d t := by
  obtain ⟨c, rfl, hc⟩ := hp.exists_lift e d h hd
  exact ⟨c, rfl, (liftEnd_eq hp.isLocalHomeomorph hc).symm, hc⟩

/-- Paths that are homotopic in a leaf have lifts with the same end. -/
theorem liftEnd_congr {e : E} (he : p e = a) {d d' : Path a b} (h : IsLeafHomotopic F d d') :
    liftEnd p e d = liftEnd p e d' := by
  obtain ⟨H, hH⟩ := h
  have hl : ∀ s : I, ∃ c : C(I, E), c 0 = e ∧ ∀ t, p (c t) = H.curry s t := fun s =>
    hp.exists_lift e _ ((H.source s).trans he.symm) (hH.comp (g := fun t => (s, t)) (by fun_prop))
  have hc := continuous_liftEnd hp.isLocalHomeomorph (e := fun _ => e) continuous_const
    (d := fun s => H.curry s) (by exact H.continuous) hl
  have h01 := (T2Space.isSeparatedMap p).const_of_comp hp.isLocalHomeomorph.isLocallyInjective hc
    (fun s s' => ?_) 0 1
  · rwa [show H.curry 0 = (d : C(I, Y)) from ContinuousMap.ext H.apply_zero,
      show H.curry 1 = (d' : C(I, Y)) from ContinuousMap.ext H.apply_one] at h01
  · have key : ∀ s, p (liftEnd p e (H.curry s)) = b := fun s => by
      obtain ⟨c, rfl, h⟩ := hl s
      rw [liftEnd_eq hp.isLocalHomeomorph h, h]
      exact H.target s
    rw [key, key]

omit [T2Space E] in
/-- Paths in a leaf with lifts that have the same ends are homotopic in the leaf. -/
theorem isLeafHomotopic_of_lift {d d' : Path a b} {c c' : C(I, E)} (hd : IsLeafMap F d)
    (hd' : IsLeafMap F d') (hc : ∀ t, p (c t) = d t) (hc' : ∀ t, p (c' t) = d' t)
    (h0 : c 0 = c' 0) (h1 : c 1 = c' 1) : IsLeafHomotopic F d d' := by
  obtain rfl : p (c 0) = a := (hc 0).trans d.source
  refine isLeafHomotopic_of_trans_symm hd hd' ?_
  let γ : Path (c 0) (c 1) := ⟨c, rfl, rfl⟩
  let γ' : Path (c 0) (c 1) := ⟨c', h0.symm, h1.symm⟩
  have he : ∀ t, p ((γ.trans γ'.symm) t) = d.trans d'.symm t := fun t => by
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs
    exacts [hc _, hc' _]
  have := hp.isLeafHomotopic (c 0) (γ.trans γ'.symm) (by
    rw [funext he]
    exact hd.trans hd'.symm)
  rwa [show (γ.trans γ'.symm).map hp.isLocalHomeomorph.continuous = d.trans d'.symm from
    Path.ext (funext he)] at this

end IsDevelopment

end FurtherProofs.GraphManifold
