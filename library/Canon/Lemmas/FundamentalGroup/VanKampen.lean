/-
The Seifert-van Kampen theorem for a cover of a space by two open sets.
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Subpath
import Mathlib.Topology.UnitInterval

/-!
# The Seifert-van Kampen theorem

Let a space `X` be the union of two open subsets `U` and `V`.

The first part of this file needs no connectedness and no base point.  A *cocycle* is a function
`Φ` from the paths of `X` to a group that is multiplicative on composable paths inside `U`,
invariant under homotopies inside `U`, and likewise for `V`.  Such a function extends in exactly
one way to a multiplicative, homotopy invariant function on all paths of `X`.  The extension is
built from *potentials* along a path: functions on the unit interval whose increments over the
intervals on which the path stays in `U` or in `V` are the values of `Φ`.  Potentials exist and
are unique by a subdivision of the interval; their final value does not change under a homotopy
by a subdivision of the square.

The second part deduces the theorem for fundamental groups: if `U`, `V` and `U ∩ V` are
path-connected and `x₀ ∈ U ∩ V`, two homomorphisms from the fundamental groups of `U` and `V`
at `x₀` to a group that agree on the fundamental group of `U ∩ V` extend in exactly one way to
the fundamental group of `X`.

## Main results

* `VanKampen.exists_extension`, `VanKampen.extension_unique`: the cocycle form.
* `FundamentalGroup.existsUnique_monoidHom_of_isOpen_union`: the universal property of the
  fundamental group of `X`.
-/

open Set unitInterval Topology

namespace Path

variable {X : Type*} [TopologicalSpace X]

/-- The path in the subspace `s` traced by a path of `X` all of whose points lie in `s`. -/
def subtypeMk {s : Set X} {a b : X} (p : Path a b) (hp : ∀ t, p t ∈ s) :
    Path (⟨a, by simpa using hp 0⟩ : s) ⟨b, by simpa using hp 1⟩ where
  toFun t := ⟨p t, hp t⟩
  continuous_toFun := p.continuous.subtype_mk hp
  source' := Subtype.ext p.source
  target' := Subtype.ext p.target

/-- The points of the restricted path are the points of the path. -/
@[simp]
theorem coe_subtypeMk_apply {s : Set X} {a b : X} (p : Path a b) (hp : ∀ t, p t ∈ s) (t : I) :
    (p.subtypeMk hp t : X) = p t :=
  rfl

/-- Paths with the same underlying function are the same path: a relation between two of them
can be moved to any other two with the same underlying functions. -/
theorem Homotopic.of_forall_eq {a b a' b' : X} {p q : Path a b} {p' q' : Path a' b'}
    (hp : ∀ t, p t = p' t) (hq : ∀ t, q t = q' t) (h : p'.Homotopic q') : p.Homotopic q := by
  have ha : a = a' := by simpa using hp 0
  have hb : b = b' := by simpa using hp 1
  subst ha hb
  have e1 : p = p' := Path.ext (funext hp)
  have e2 : q = q' := Path.ext (funext hq)
  rw [e1, e2]
  exact h

/-- Restricting a composite path to a subspace composes the restrictions. -/
theorem subtypeMk_trans {s : Set X} {a b c : X} (p : Path a b) (q : Path b c)
    (hp : ∀ t, p t ∈ s) (hq : ∀ t, q t ∈ s) (h : ∀ t, (p.trans q) t ∈ s) :
    (p.trans q).subtypeMk h = (p.subtypeMk hp).trans (q.subtypeMk hq) := by
  ext t
  simp only [coe_subtypeMk_apply, Path.trans_apply]
  split_ifs <;> rfl

/-- Restricting the reverse of a path to a subspace reverses the restriction. -/
theorem subtypeMk_symm {s : Set X} {a b : X} (p : Path a b) (hp : ∀ t, p t ∈ s)
    (h : ∀ t, p.symm t ∈ s) : p.symm.subtypeMk h = (p.subtypeMk hp).symm :=
  rfl

/-- A composite of two paths inside `s` stays inside `s`. -/
theorem trans_mem {s : Set X} {a b c : X} {p : Path a b} {q : Path b c}
    (hp : ∀ t, p t ∈ s) (hq : ∀ t, q t ∈ s) (t : I) : (p.trans q) t ∈ s := by
  have : (p.trans q) t ∈ range (p.trans q) := mem_range_self t
  rw [Path.trans_range] at this
  rcases this with ⟨u, hu⟩ | ⟨u, hu⟩
  · rw [← hu]; exact hp u
  · rw [← hu]; exact hq u

/-- The reverse of a path inside `s` stays inside `s`. -/
theorem symm_mem {s : Set X} {a b : X} {p : Path a b} (hp : ∀ t, p t ∈ s) (t : I) :
    p.symm t ∈ s :=
  hp _

/-- Conjugating by paths from a base point turns the composition of paths into the composition
of loops. -/
theorem Homotopic.conj_trans {y a b c : X} (A : Path y a) (B : Path y b) (C : Path y c)
    (P : Path a b) (Q : Path b c) :
    (A.trans ((P.trans Q).trans C.symm)).Homotopic
      ((A.trans (P.trans B.symm)).trans (B.trans (Q.trans C.symm))) := by
  rw [← Path.Homotopic.Quotient.eq]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.symm _),
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

/-- Conjugating a loop by the constant path does not change its class. -/
theorem Homotopic.refl_conj {y : X} (l : Path y y) :
    ((Path.refl y).trans (l.trans (Path.refl y).symm)).Homotopic l := by
  rw [← Path.Homotopic.Quotient.eq]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_refl, Path.refl_symm,
    Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_refl]

end Path

/-- The straight path between two points of the unit interval. -/
def unitInterval.straightPath (u v : I) : Path u v where
  toFun := Icc.convexComb u v
  continuous_toFun := Icc.continuous_convexComb u v
  source' := Icc.convexComb_zero u v
  target' := Icc.convexComb_one u v

/-- The straight path between two points of the unit interval is their convex combination. -/
@[simp]
theorem unitInterval.straightPath_apply (u v x : I) :
    unitInterval.straightPath u v x = Icc.convexComb u v x :=
  rfl

/-- The unit square is simply connected. -/
theorem unitInterval.simplyConnectedSpace_prod : SimplyConnectedSpace (I × I) :=
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  inferInstance

namespace VanKampen

/-- A function on paths takes the same value on two paths with the same underlying function. -/
theorem congr_of_forall_eq {X : Type*} [TopologicalSpace X] {H : Type*}
    (Φ : ∀ a b : X, Path a b → H) {a b a' b' : X} (p : Path a b) (q : Path a' b')
    (h : ∀ t, p t = q t) : Φ _ _ p = Φ _ _ q := by
  have ha : a = a' := by simpa using h 0
  have hb : b = b' := by simpa using h 1
  subst ha hb
  rw [Path.ext (funext h)]

variable {X : Type*} [TopologicalSpace X] {H : Type*} [Group H]

/-- The function `Φ` on the paths of `X` is a cocycle on the paths inside `s`: it is
multiplicative on composable paths inside `s` and takes the same value on two paths inside `s`
that are homotopic inside `s`. -/
def IsCocycleOn (s : Set X) (Φ : ∀ a b : X, Path a b → H) : Prop :=
  (∀ {a b c : X} (p : Path a b) (q : Path b c), (∀ t, p t ∈ s) → (∀ t, q t ∈ s) →
      Φ _ _ (p.trans q) = Φ _ _ p * Φ _ _ q) ∧
    ∀ {a b : X} (p q : Path a b) (hp : ∀ t, p t ∈ s) (hq : ∀ t, q t ∈ s),
      (p.subtypeMk hp).Homotopic (q.subtypeMk hq) → Φ _ _ p = Φ _ _ q

section Cocycle

variable {s : Set X} {Φ : ∀ a b : X, Path a b → H}

/-- A cocycle on the paths inside `s` takes the same value on the images of any two paths with the
same end points under a map of a simply connected space into `s`. -/
theorem IsCocycleOn.map_eq (h : IsCocycleOn s Φ) {Z : Type*} [TopologicalSpace Z]
    [SimplyConnectedSpace Z] (g : C(Z, X)) (hg : ∀ z, g z ∈ s) {z z' : Z} (e e' : Path z z') :
    Φ _ _ (e.map g.continuous) = Φ _ _ (e'.map g.continuous) := by
  let g' : C(Z, s) := ⟨fun z => ⟨g z, hg z⟩, g.continuous.subtype_mk hg⟩
  refine h.2 _ _ (fun t => hg _) (fun t => hg _) ?_
  exact Path.Homotopic.of_forall_eq (p' := e.map g'.continuous) (q' := e'.map g'.continuous)
    (fun t => rfl) (fun t => rfl) ((SimplyConnectedSpace.paths_homotopic e e').map g')

/-- A cocycle on the paths inside `s` is multiplicative on the images of composable paths under a
map into `s`. -/
theorem IsCocycleOn.map_trans (h : IsCocycleOn s Φ) {Z : Type*} [TopologicalSpace Z]
    (g : C(Z, X)) (hg : ∀ z, g z ∈ s) {z z' z'' : Z} (e : Path z z') (e' : Path z' z'') :
    Φ _ _ ((e.trans e').map g.continuous) =
      Φ _ _ (e.map g.continuous) * Φ _ _ (e'.map g.continuous) := by
  rw [Path.map_trans]
  exact h.1 _ _ (fun t => hg _) (fun t => hg _)

/-- A cocycle on the paths inside `s` is trivial on the constant paths of `s`. -/
theorem IsCocycleOn.refl (h : IsCocycleOn s Φ) {a : X} (ha : a ∈ s) : Φ _ _ (Path.refl a) = 1 := by
  have := h.1 (Path.refl a) (Path.refl a) (fun _ => ha) (fun _ => ha)
  rw [Path.refl_trans_refl] at this
  exact (mul_eq_left.1 this.symm)

/-- A cocycle on the paths inside `s` is trivial on every path that stays at one point of `s`. -/
theorem IsCocycleOn.of_forall_eq_const (h : IsCocycleOn s Φ) {a b c : X} (hc : c ∈ s)
    (p : Path a b) (hp : ∀ t, p t = c) : Φ _ _ p = 1 := by
  rw [congr_of_forall_eq Φ p (Path.refl c) hp, h.refl hc]

end Cocycle


section Interval

variable {s : Set X} {Φ : ∀ a b : X, Path a b → H} {a b : X}

/-- A piece of a path stays in `s` if the path does so on the corresponding interval. -/
theorem subpath_mem_of_le (γ : Path a b) {u v : I} (huv : u ≤ v)
    (hγ : ∀ x ∈ Icc u v, γ x ∈ s) (x : I) : γ.subpath u v x ∈ s :=
  hγ _ ⟨Icc.le_convexComb huv x, Icc.convexComb_le huv x⟩

/-- A cocycle is additive along the subdivision of a path inside `s`. -/
theorem IsCocycleOn.subpath_mul (h : IsCocycleOn s Φ) (γ : Path a b) {u r v : I} (hur : u ≤ r)
    (hrv : r ≤ v) (hγ : ∀ x ∈ Icc u v, γ x ∈ s) :
    Φ _ _ (γ.subpath u v) = Φ _ _ (γ.subpath u r) * Φ _ _ (γ.subpath r v) := by
  have huv : u ≤ v := hur.trans hrv
  let g : C(I, X) := ⟨γ.subpath u v, (γ.subpath u v).continuous⟩
  have hg : ∀ z, g z ∈ s := subpath_mem_of_le γ huv hγ
  obtain ⟨ρ, hρ⟩ : ∃ ρ : I, r = Icc.convexComb u v ρ := ⟨_, Icc.eq_convexComb hur hrv⟩
  have h1 : Φ _ _ (γ.subpath u r) = Φ _ _ ((straightPath 0 ρ).map g.continuous) := by
    refine congr_of_forall_eq Φ _ _ fun x => ?_
    change γ (Icc.convexComb u r x) = γ (Icc.convexComb u v (Icc.convexComb 0 ρ x))
    congr 1
    apply Subtype.ext
    rw [hρ]
    simp only [Icc.coe_convexComb, Icc.coe_zero]
    ring
  have h2 : Φ _ _ (γ.subpath r v) = Φ _ _ ((straightPath ρ 1).map g.continuous) := by
    refine congr_of_forall_eq Φ _ _ fun x => ?_
    change γ (Icc.convexComb r v x) = γ (Icc.convexComb u v (Icc.convexComb ρ 1 x))
    congr 1
    apply Subtype.ext
    rw [hρ]
    simp only [Icc.coe_convexComb, Icc.coe_one]
    ring
  have h3 : Φ _ _ (γ.subpath u v) = Φ _ _ ((straightPath 0 1).map g.continuous) := by
    refine congr_of_forall_eq Φ _ _ fun x => ?_
    change γ (Icc.convexComb u v x) = γ (Icc.convexComb u v (Icc.convexComb 0 1 x))
    rw [Icc.convexComb_zero_one]
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  rw [h1, h2, h3, h.map_eq g hg (straightPath 0 1) ((straightPath 0 ρ).trans (straightPath ρ 1)),
    h.map_trans g hg]

end Interval


section Potential

variable {U V : Set X} {Φ : ∀ a b : X, Path a b → H} {a b : X}

/-- The path `γ` stays in `U` or stays in `V` on the interval `[u, v]`. -/
def SmallOn (U V : Set X) (γ : Path a b) (u v : I) : Prop :=
  (∀ x ∈ Icc u v, γ x ∈ U) ∨ ∀ x ∈ Icc u v, γ x ∈ V

/-- A path that stays in `U` or in `V` on an interval does so on every smaller interval. -/
theorem SmallOn.mono {γ : Path a b} {u v u' v' : I} (h : SmallOn U V γ u v) (hu : u ≤ u')
    (hv : v' ≤ v) : SmallOn U V γ u' v' :=
  h.imp (fun h x hx => h x ⟨hu.trans hx.1, hx.2.trans hv⟩)
    fun h x hx => h x ⟨hu.trans hx.1, hx.2.trans hv⟩

/-- Every path has a subdivision into pieces that stay in `U` or stay in `V`. -/
theorem exists_subdivision (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    (γ : Path a b) :
    ∃ t : ℕ → I, t 0 = 0 ∧ Monotone t ∧ (∃ n, ∀ m ≥ n, t m = 1) ∧
      ∀ k, SmallOn U V γ (t k) (t (k + 1)) := by
  let c : Bool → Set I := fun i => if i then γ ⁻¹' U else γ ⁻¹' V
  have hc₁ : ∀ i, IsOpen (c i) := by
    intro i
    cases i
    · exact hV.preimage γ.continuous
    · exact hU.preimage γ.continuous
  have hc₂ : (univ : Set I) ⊆ ⋃ i, c i := by
    intro t _
    have : γ t ∈ U ∪ V := by rw [hUV]; trivial
    rcases this with h | h
    · exact mem_iUnion.2 ⟨true, h⟩
    · exact mem_iUnion.2 ⟨false, h⟩
  obtain ⟨t, ht0, htm, hn, ht⟩ := exists_monotone_Icc_subset_open_cover_unitInterval hc₁ hc₂
  refine ⟨t, ht0, htm, hn, fun k => ?_⟩
  obtain ⟨i, hi⟩ := ht k
  cases i
  · exact Or.inr fun x hx => hi hx
  · exact Or.inl fun x hx => hi hx

/-- A cocycle for the cover is additive along the subdivision of a piece of a path that stays in
`U` or in `V`. -/
theorem SmallOn.subpath_mul (hcU : IsCocycleOn U Φ) (hcV : IsCocycleOn V Φ) {γ : Path a b}
    {u r v : I} (h : SmallOn U V γ u v) (hur : u ≤ r) (hrv : r ≤ v) :
    Φ _ _ (γ.subpath u v) = Φ _ _ (γ.subpath u r) * Φ _ _ (γ.subpath r v) := by
  rcases h with h | h
  · exact hcU.subpath_mul γ hur hrv h
  · exact hcV.subpath_mul γ hur hrv h

/-- A cocycle for the cover is trivial on the pieces of length zero of a path. -/
theorem SmallOn.subpath_self (hcU : IsCocycleOn U Φ) (hcV : IsCocycleOn V Φ) {γ : Path a b}
    {u : I} (h : SmallOn U V γ u u) : Φ _ _ (γ.subpath u u) = 1 := by
  rw [Path.subpath_self]
  rcases h with h | h
  · exact hcU.refl (h u ⟨le_rfl, le_rfl⟩)
  · exact hcV.refl (h u ⟨le_rfl, le_rfl⟩)

/-- The function `w` on the unit interval is a potential of `Φ` along `γ` up to the time `τ`:
its increment over every interval before `τ` on which `γ` stays in `U` or in `V` is the value of
`Φ` on the corresponding piece of `γ`. -/
def IsPotential (U V : Set X) (Φ : ∀ a b : X, Path a b → H) (γ : Path a b) (τ : I)
    (w : I → H) : Prop :=
  ∀ u v : I, u ≤ v → v ≤ τ → SmallOn U V γ u v → w v = w u * Φ _ _ (γ.subpath u v)

/-- Every path has a potential that starts at `1`. -/
theorem exists_isPotential (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    (hcU : IsCocycleOn U Φ) (hcV : IsCocycleOn V Φ) (γ : Path a b) :
    ∃ w : I → H, w 0 = 1 ∧ IsPotential U V Φ γ 1 w := by
  obtain ⟨t, ht0, htm, ⟨n, hn⟩, ht⟩ := exists_subdivision hU hV hUV γ
  have key : ∀ k, ∃ w : I → H, w 0 = 1 ∧ IsPotential U V Φ γ (t k) w := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun _ => 1, rfl, fun u v huv hv hs => ?_⟩
      rw [ht0] at hv
      have hv0 : v = 0 := le_antisymm hv nonneg'
      have hu0 : u = 0 := le_antisymm (huv.trans hv) nonneg'
      subst hv0 hu0
      rw [hs.subpath_self hcU hcV, mul_one]
    | succ k ih =>
      obtain ⟨w, hw0, hw⟩ := ih
      classical
      refine ⟨fun x => if x ≤ t k then w x else w (t k) * Φ _ _ (γ.subpath (t k) x), ?_, ?_⟩
      · simp [hw0]
      · intro u v huv hv hs
        by_cases hvk : v ≤ t k
        · have huk : u ≤ t k := huv.trans hvk
          simp only [hvk, huk, if_true]
          exact hw u v huv hvk hs
        · have hkv : t k ≤ v := le_of_not_ge hvk
          by_cases huk : u ≤ t k
          · simp only [hvk, huk, if_true, if_false]
            rw [hw u (t k) huk le_rfl (hs.mono le_rfl hkv), hs.subpath_mul hcU hcV huk hkv,
              mul_assoc]
          · have hku : t k ≤ u := le_of_not_ge huk
            simp only [hvk, huk, if_false]
            rw [((ht k).mono le_rfl hv).subpath_mul hcU hcV hku huv, mul_assoc]
  obtain ⟨w, hw0, hw⟩ := key n
  rw [hn n le_rfl] at hw
  exact ⟨w, hw0, hw⟩

/-- Two potentials along the same path with the same initial value are equal. -/
theorem IsPotential.eq (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ) {γ : Path a b}
    {w w' : I → H} (hw : IsPotential U V Φ γ 1 w) (hw' : IsPotential U V Φ γ 1 w')
    (h0 : w 0 = w' 0) (x : I) : w x = w' x := by
  obtain ⟨t, ht0, htm, ⟨n, hn⟩, ht⟩ := exists_subdivision hU hV hUV γ
  have key : ∀ k, ∀ x, x ≤ t k → w x = w' x := by
    intro k
    induction k with
    | zero =>
      intro x hx
      rw [ht0] at hx
      rw [le_antisymm hx nonneg', h0]
    | succ k ih =>
      intro x hx
      by_cases hxk : x ≤ t k
      · exact ih x hxk
      · have hkx : t k ≤ x := le_of_not_ge hxk
        rw [hw (t k) x hkx x.2.2 ((ht k).mono le_rfl hx),
          hw' (t k) x hkx x.2.2 ((ht k).mono le_rfl hx), ih (t k) le_rfl]
  exact key n x (by rw [hn n le_rfl]; exact x.2.2)

end Potential


section Reparam

variable {U V : Set X} {Φ : ∀ a b : X, Path a b → H} {a b : X}

/-- A left translate of a potential is a potential. -/
theorem IsPotential.const_mul {γ : Path a b} {τ : I} {w : I → H}
    (hw : IsPotential U V Φ γ τ w) (c : H) : IsPotential U V Φ γ τ fun x => c * w x := by
  intro u v huv hv hs
  change c * w v = c * w u * Φ _ _ (γ.subpath u v)
  rw [hw u v huv hv hs, mul_assoc]

/-- A potential along `γ` restricts to a potential along every piece of `γ`. -/
theorem IsPotential.comp_convexComb {γ : Path a b} {a' b' : X} (γ' : Path a' b') {θ₀ θ₁ : I}
    (hθ : θ₀ ≤ θ₁) (hγ : ∀ x, γ' x = γ (Icc.convexComb θ₀ θ₁ x)) {w : I → H}
    (hw : IsPotential U V Φ γ 1 w) :
    IsPotential U V Φ γ' 1 fun x => w (Icc.convexComb θ₀ θ₁ x) := by
  intro u v huv _ hs
  have hθ' : (θ₀ : ℝ) ≤ θ₁ := hθ
  have huv' : (u : ℝ) ≤ v := huv
  have hmono : Icc.convexComb θ₀ θ₁ u ≤ Icc.convexComb θ₀ θ₁ v := by
    change ((Icc.convexComb θ₀ θ₁ u : I) : ℝ) ≤ (Icc.convexComb θ₀ θ₁ v : I)
    simp only [Icc.coe_convexComb]
    nlinarith [mul_nonneg (sub_nonneg.2 huv') (sub_nonneg.2 hθ')]
  have key : ∀ y ∈ Icc (Icc.convexComb θ₀ θ₁ u) (Icc.convexComb θ₀ θ₁ v),
      ∃ x ∈ Icc u v, y = Icc.convexComb θ₀ θ₁ x := by
    intro y hy
    obtain ⟨ρ, hρ⟩ : ∃ ρ : I, y = Icc.convexComb (Icc.convexComb θ₀ θ₁ u)
        (Icc.convexComb θ₀ θ₁ v) ρ := ⟨_, Icc.eq_convexComb hy.1 hy.2⟩
    refine ⟨Icc.convexComb u v ρ, ⟨Icc.le_convexComb huv ρ, Icc.convexComb_le huv ρ⟩, ?_⟩
    rw [hρ]
    apply Subtype.ext
    simp only [Icc.coe_convexComb]
    ring
  have hsmall : SmallOn U V γ (Icc.convexComb θ₀ θ₁ u) (Icc.convexComb θ₀ θ₁ v) := by
    refine hs.imp (fun h y hy => ?_) (fun h y hy => ?_)
    · obtain ⟨x, hx, rfl⟩ := key y hy
      rw [← hγ]
      exact h x hx
    · obtain ⟨x, hx, rfl⟩ := key y hy
      rw [← hγ]
      exact h x hx
  change w (Icc.convexComb θ₀ θ₁ v) = w (Icc.convexComb θ₀ θ₁ u) * Φ _ _ (γ'.subpath u v)
  rw [hw _ _ hmono le_one' hsmall]
  congr 1
  refine congr_of_forall_eq Φ _ _ fun x => ?_
  change γ (Icc.convexComb _ _ x) = γ' (Icc.convexComb u v x)
  rw [hγ]
  congr 1
  apply Subtype.ext
  simp only [Icc.coe_convexComb]
  ring

/-- Along a path that stays in `U` or stays in `V`, the final value of a potential starting at
`1` is the value of the cocycle. -/
theorem IsPotential.eq_of_small (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    (hcU : IsCocycleOn U Φ) (hcV : IsCocycleOn V Φ) {γ : Path a b} {w : I → H}
    (hw : IsPotential U V Φ γ 1 w) (hw0 : w 0 = 1) (h : (∀ t, γ t ∈ U) ∨ ∀ t, γ t ∈ V) :
    w 1 = Φ _ _ γ := by
  have hs : SmallOn U V γ 0 1 := h.imp (fun h x _ => h x) fun h x _ => h x
  have hw' : IsPotential U V Φ γ 1 fun x => Φ _ _ (γ.subpath 0 x) := by
    intro u v huv _ _
    exact (hs.mono le_rfl le_one').subpath_mul hcU hcV nonneg' huv
  have h0 : w 0 = Φ _ _ (γ.subpath 0 0) := by
    rw [hw0, (hs.mono le_rfl nonneg').subpath_self hcU hcV]
  rw [IsPotential.eq hU hV hUV hw hw' h0 1]
  refine congr_of_forall_eq Φ _ _ fun x => ?_
  change γ (Icc.convexComb 0 1 x) = γ x
  rw [Icc.convexComb_zero_one]

/-- The final value of a potential starting at `1` is multiplicative in the path. -/
theorem IsPotential.trans_eq (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ) {c : X}
    {γ : Path a b} {γ' : Path b c} {w w' w'' : I → H}
    (hw : IsPotential U V Φ γ 1 w) (hw0 : w 0 = 1)
    (hw' : IsPotential U V Φ γ' 1 w') (hw'0 : w' 0 = 1)
    (hw'' : IsPotential U V Φ (γ.trans γ') 1 w'') (hw''0 : w'' 0 = 1) :
    w'' 1 = w 1 * w' 1 := by
  let half : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have hγ : ∀ x, γ x = (γ.trans γ') (Icc.convexComb 0 half x) := by
    intro x
    have hx : ((Icc.convexComb 0 half x : I) : ℝ) = x / 2 := by
      simp only [Icc.coe_convexComb, Icc.coe_zero, half]
      ring
    have hx' : ((Icc.convexComb 0 half x : I) : ℝ) ≤ 1 / 2 := by
      rw [hx]
      linarith [x.2.2]
    rw [Path.trans_apply, dif_pos hx']
    congr 1
    apply Subtype.ext
    simp only [hx]
    ring
  have hγ' : ∀ x, γ' x = (γ.trans γ') (Icc.convexComb half 1 x) := by
    intro x
    have hx : ((Icc.convexComb half 1 x : I) : ℝ) = (1 + x) / 2 := by
      simp only [Icc.coe_convexComb, Icc.coe_one, half]
      ring
    rw [Path.trans_apply]
    split_ifs with hx'
    · have hx0 : (x : ℝ) = 0 := by
        rw [hx] at hx'
        linarith [x.2.1]
      have e1 : x = 0 := Subtype.ext hx0
      have e2 : (⟨2 * ((Icc.convexComb half 1 x : I) : ℝ), (unitInterval.mul_pos_mem_iff
          zero_lt_two).2 ⟨(Icc.convexComb half 1 x).2.1, hx'⟩⟩ : I) = 1 := by
        apply Subtype.ext
        simp only [hx, hx0, Icc.coe_one]
        ring
      rw [e2, e1, γ.target, γ'.source]
    · congr 1
      apply Subtype.ext
      simp only [hx]
      ring
  have h1 := IsPotential.eq hU hV hUV hw (hw''.comp_convexComb γ nonneg' hγ)
    (by rw [hw0, Icc.convexComb_zero, hw''0]) 1
  have h2 := IsPotential.eq hU hV hUV hw'
    ((hw''.comp_convexComb γ' le_one' hγ').const_mul (w'' half)⁻¹)
    (by rw [hw'0, Icc.convexComb_zero, inv_mul_cancel]) 1
  rw [Icc.convexComb_one] at h1 h2
  rw [h1, h2, mul_inv_cancel_left]

end Reparam


section Square

variable {U V : Set X} {Φ : ∀ a b : X, Path a b → H} {a b : X}

/-- The path traced by a map of the square along a segment parallel to the second axis. -/
def hEdge (F : C(I × I, X)) (s t t' : I) : Path (F (s, t)) (F (s, t')) where
  toFun x := F (s, Icc.convexComb t t' x)
  continuous_toFun := F.continuous.comp (continuous_const.prodMk (Icc.continuous_convexComb t t'))
  source' := by simp
  target' := by simp

/-- The path traced by a map of the square along a segment parallel to the first axis. -/
def vEdge (F : C(I × I, X)) (s s' t : I) : Path (F (s, t)) (F (s', t)) where
  toFun x := F (Icc.convexComb s s' x, t)
  continuous_toFun := F.continuous.comp ((Icc.continuous_convexComb s s').prodMk continuous_const)
  source' := by simp
  target' := by simp

/-- A cocycle takes the same value along the two pairs of adjacent sides of a rectangle that is
mapped into `s`. -/
theorem IsCocycleOn.rectangle {A : Set X} (h : IsCocycleOn A Φ) (F : C(I × I, X)) {s s' t t' : I}
    (hs : s ≤ s') (ht : t ≤ t') (hF : ∀ z ∈ Icc s s' ×ˢ Icc t t', F z ∈ A) :
    Φ _ _ (hEdge F s t t') * Φ _ _ (vEdge F s s' t') =
      Φ _ _ (vEdge F s s' t) * Φ _ _ (hEdge F s' t t') := by
  let G : C(I × I, X) := ⟨fun z => F (Icc.convexComb s s' z.1, Icc.convexComb t t' z.2),
    F.continuous.comp (((Icc.continuous_convexComb s s').comp continuous_fst).prodMk
      ((Icc.continuous_convexComb t t').comp continuous_snd))⟩
  have hG : ∀ z, G z ∈ A := fun z => hF _
    ⟨⟨Icc.le_convexComb hs _, Icc.convexComb_le hs _⟩,
      ⟨Icc.le_convexComb ht _, Icc.convexComb_le ht _⟩⟩
  have := unitInterval.simplyConnectedSpace_prod
  have e := h.map_eq G hG
    (((Path.refl (0 : I)).prod (straightPath 0 1)).trans ((straightPath 0 1).prod (Path.refl 1)))
    (((straightPath 0 1).prod (Path.refl (0 : I))).trans ((Path.refl 1).prod (straightPath 0 1)))
  rw [h.map_trans G hG, h.map_trans G hG] at e
  have e1 : Φ _ _ (((Path.refl (0 : I)).prod (straightPath 0 1)).map G.continuous) =
      Φ _ _ (hEdge F s t t') := by
    refine congr_of_forall_eq Φ _ _ fun x => ?_
    change F (Icc.convexComb s s' 0, Icc.convexComb t t' (Icc.convexComb 0 1 x)) =
      F (s, Icc.convexComb t t' x)
    rw [Icc.convexComb_zero, Icc.convexComb_zero_one]
  have e2 : Φ _ _ (((straightPath 0 1).prod (Path.refl (1 : I))).map G.continuous) =
      Φ _ _ (vEdge F s s' t') := by
    refine congr_of_forall_eq Φ _ _ fun x => ?_
    change F (Icc.convexComb s s' (Icc.convexComb 0 1 x), Icc.convexComb t t' 1) =
      F (Icc.convexComb s s' x, t')
    rw [Icc.convexComb_one, Icc.convexComb_zero_one]
  have e3 : Φ _ _ (((straightPath 0 1).prod (Path.refl (0 : I))).map G.continuous) =
      Φ _ _ (vEdge F s s' t) := by
    refine congr_of_forall_eq Φ _ _ fun x => ?_
    change F (Icc.convexComb s s' (Icc.convexComb 0 1 x), Icc.convexComb t t' 0) =
      F (Icc.convexComb s s' x, t)
    rw [Icc.convexComb_zero, Icc.convexComb_zero_one]
  have e4 : Φ _ _ (((Path.refl (1 : I)).prod (straightPath 0 1)).map G.continuous) =
      Φ _ _ (hEdge F s' t t') := by
    refine congr_of_forall_eq Φ _ _ fun x => ?_
    change F (Icc.convexComb s s' 1, Icc.convexComb t t' (Icc.convexComb 0 1 x)) =
      F (s', Icc.convexComb t t' x)
    rw [Icc.convexComb_one, Icc.convexComb_zero_one]
  rwa [e1, e2, e3, e4] at e

/-- Potentials starting at `1` along two nearby stages of a homotopy have the same final
value. -/
theorem IsPotential.eq_of_strip (hUV : U ∪ V = univ) (hcU : IsCocycleOn U Φ)
    (hcV : IsCocycleOn V Φ) {p q : Path a b} (F : p.Homotopy q) {s s' : I} (hs : s ≤ s')
    {t : ℕ → I} (ht0 : t 0 = 0) (htm : Monotone t) {n : ℕ} (hn : t n = 1)
    (hF : ∀ m, (∀ z ∈ Icc s s' ×ˢ Icc (t m) (t (m + 1)), F z ∈ U) ∨
      ∀ z ∈ Icc s s' ×ˢ Icc (t m) (t (m + 1)), F z ∈ V)
    {w w' : I → H} (hw : IsPotential U V Φ (F.eval s) 1 w) (hw0 : w 0 = 1)
    (hw' : IsPotential U V Φ (F.eval s') 1 w') (hw'0 : w' 0 = 1) : w 1 = w' 1 := by
  let F' : C(I × I, X) := F.toHomotopy.toContinuousMap
  have hconst : ∀ (c : X) (x : I), (∀ y, F (y, x) = c) → Φ _ _ (vEdge F' s s' x) = 1 := by
    intro c x hc
    have hcUV : c ∈ U ∪ V := by rw [hUV]; trivial
    rcases hcUV with h | h
    · exact hcU.of_forall_eq_const h _ fun y => hc _
    · exact hcV.of_forall_eq_const h _ fun y => hc _
  have key : ∀ m, w (t m) * Φ _ _ (vEdge F' s s' (t m)) = w' (t m) := by
    intro m
    induction m with
    | zero => rw [ht0, hw0, hw'0, one_mul, hconst a 0 fun y => F.source y]
    | succ m ih =>
      have hle : t m ≤ t (m + 1) := htm (Nat.le_succ m)
      have e1 : w (t (m + 1)) = w (t m) * Φ _ _ (hEdge F' s (t m) (t (m + 1))) := by
        rw [hw (t m) (t (m + 1)) hle le_one' ((hF m).imp
          (fun h x hx => h (s, x) ⟨⟨le_rfl, hs⟩, hx⟩) fun h x hx => h (s, x) ⟨⟨le_rfl, hs⟩, hx⟩)]
        congr 1
      have e2 : w' (t (m + 1)) = w' (t m) * Φ _ _ (hEdge F' s' (t m) (t (m + 1))) := by
        rw [hw' (t m) (t (m + 1)) hle le_one' ((hF m).imp
          (fun h x hx => h (s', x) ⟨⟨hs, le_rfl⟩, hx⟩) fun h x hx => h (s', x) ⟨⟨hs, le_rfl⟩, hx⟩)]
        congr 1
      have cell : Φ _ _ (hEdge F' s (t m) (t (m + 1))) * Φ _ _ (vEdge F' s s' (t (m + 1))) =
          Φ _ _ (vEdge F' s s' (t m)) * Φ _ _ (hEdge F' s' (t m) (t (m + 1))) := by
        rcases hF m with h | h
        · exact hcU.rectangle F' hs hle h
        · exact hcV.rectangle F' hs hle h
      rw [e1, mul_assoc, cell, ← mul_assoc, ih, e2]
  have := key n
  rwa [hn, hconst b 1 fun y => F.target y, mul_one] at this

/-- Potentials starting at `1` along homotopic paths have the same final value. -/
theorem IsPotential.eq_of_homotopy (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    (hcU : IsCocycleOn U Φ) (hcV : IsCocycleOn V Φ) {p q : Path a b} (F : p.Homotopy q)
    {w w' : I → H} (hw : IsPotential U V Φ p 1 w) (hw0 : w 0 = 1)
    (hw' : IsPotential U V Φ q 1 w') (hw'0 : w' 0 = 1) : w 1 = w' 1 := by
  let c : Bool → Set (I × I) := fun i => if i then F ⁻¹' U else F ⁻¹' V
  have hc₁ : ∀ i, IsOpen (c i) := by
    intro i
    cases i
    · exact hV.preimage F.continuous
    · exact hU.preimage F.continuous
  have hc₂ : (univ : Set (I × I)) ⊆ ⋃ i, c i := by
    intro z _
    have : F z ∈ U ∪ V := by rw [hUV]; trivial
    rcases this with h | h
    · exact mem_iUnion.2 ⟨true, h⟩
    · exact mem_iUnion.2 ⟨false, h⟩
  obtain ⟨t, ht0, htm, ⟨n, hn⟩, ht⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval_prod_self hc₁ hc₂
  have hF : ∀ k m, (∀ z ∈ Icc (t k) (t (k + 1)) ×ˢ Icc (t m) (t (m + 1)), F z ∈ U) ∨
      ∀ z ∈ Icc (t k) (t (k + 1)) ×ˢ Icc (t m) (t (m + 1)), F z ∈ V := by
    intro k m
    obtain ⟨i, hi⟩ := ht k m
    cases i
    · exact Or.inr fun z hz => hi hz
    · exact Or.inl fun z hz => hi hz
  have key : ∀ k, ∀ v : I → H, IsPotential U V Φ (F.eval (t k)) 1 v → v 0 = 1 → v 1 = w 1 := by
    intro k
    induction k with
    | zero =>
      intro v hv hv0
      rw [ht0, Path.Homotopy.eval_zero] at hv
      exact IsPotential.eq hU hV hUV hv hw (hv0.trans hw0.symm) 1
    | succ k ih =>
      intro v hv hv0
      obtain ⟨v₀, hv₀0, hv₀⟩ := exists_isPotential hU hV hUV hcU hcV (F.eval (t k))
      rw [← ih v₀ hv₀ hv₀0]
      exact (IsPotential.eq_of_strip hUV hcU hcV F (htm (Nat.le_succ k)) ht0 htm (hn n le_rfl)
        (hF k) hv₀ hv₀0 hv hv0).symm
  refine (key n w' ?_ hw'0).symm
  rw [hn n le_rfl, Path.Homotopy.eval_one]
  exact hw'

end Square

section Main

variable {U V : Set X} {Φ : ∀ a b : X, Path a b → H}

/-- **Seifert-van Kampen theorem, cocycle form: existence.**  Let `X` be covered by two open
sets `U` and `V`, and let `Φ` assign an element of a group to every path of `X`, in such a way
that it is multiplicative on composable paths inside `U`, invariant under homotopies inside `U`,
and likewise for `V`.  Then there is a function `Ψ` on all paths of `X` that is multiplicative,
invariant under homotopy, and agrees with `Φ` on the paths inside `U` and on the paths inside
`V`. -/
theorem exists_extension (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    (hcU : IsCocycleOn U Φ) (hcV : IsCocycleOn V Φ) :
    ∃ Ψ : ∀ a b : X, Path a b → H,
      (∀ {a b : X} (p : Path a b), ((∀ t, p t ∈ U) ∨ ∀ t, p t ∈ V) → Ψ _ _ p = Φ _ _ p) ∧
      (∀ {a b c : X} (p : Path a b) (q : Path b c), Ψ _ _ (p.trans q) = Ψ _ _ p * Ψ _ _ q) ∧
      ∀ {a b : X} (p q : Path a b), p.Homotopic q → Ψ _ _ p = Ψ _ _ q := by
  choose W hW0 hW using fun (a b : X) (γ : Path a b) => exists_isPotential hU hV hUV hcU hcV γ
  refine ⟨fun a b γ => W a b γ 1, ?_, ?_, ?_⟩
  · intro a b p hp
    exact (hW a b p).eq_of_small hU hV hUV hcU hcV (hW0 a b p) hp
  · intro a b c p q
    exact IsPotential.trans_eq hU hV hUV (hW _ _ p) (hW0 _ _ p) (hW _ _ q) (hW0 _ _ q)
      (hW _ _ (p.trans q)) (hW0 _ _ (p.trans q))
  · rintro a b p q ⟨F⟩
    exact IsPotential.eq_of_homotopy hU hV hUV hcU hcV F (hW _ _ p) (hW0 _ _ p) (hW _ _ q)
      (hW0 _ _ q)

/-- **Seifert-van Kampen theorem, cocycle form: uniqueness.**  Two multiplicative and
homotopy invariant functions on the paths of `X` that agree on the paths inside `U` and on the
paths inside `V` are equal. -/
theorem extension_unique (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    {Ψ : ∀ a b : X, Path a b → H}
    (hΨ : ∀ {a b c : X} (p : Path a b) (q : Path b c), Ψ _ _ (p.trans q) = Ψ _ _ p * Ψ _ _ q)
    (hΨ' : ∀ {a b : X} (p q : Path a b), p.Homotopic q → Ψ _ _ p = Ψ _ _ q)
    (hΦ : ∀ {a b c : X} (p : Path a b) (q : Path b c), Φ _ _ (p.trans q) = Φ _ _ p * Φ _ _ q)
    (hΦ' : ∀ {a b : X} (p q : Path a b), p.Homotopic q → Φ _ _ p = Φ _ _ q)
    (h : ∀ {a b : X} (p : Path a b), ((∀ t, p t ∈ U) ∨ ∀ t, p t ∈ V) → Ψ _ _ p = Φ _ _ p)
    {a b : X} (γ : Path a b) : Ψ _ _ γ = Φ _ _ γ := by
  have pot : ∀ Θ : ∀ a b : X, Path a b → H,
      (∀ {a b c : X} (p : Path a b) (q : Path b c), Θ _ _ (p.trans q) = Θ _ _ p * Θ _ _ q) →
      (∀ {a b : X} (p q : Path a b), p.Homotopic q → Θ _ _ p = Θ _ _ q) →
      (∀ {a b : X} (p : Path a b), ((∀ t, p t ∈ U) ∨ ∀ t, p t ∈ V) → Θ _ _ p = Φ _ _ p) →
      IsPotential U V Φ γ 1 (fun x => Θ _ _ (γ.subpath 0 x)) ∧ Θ _ _ (γ.subpath 0 0) = 1 := by
    intro Θ h1 h2 h3
    refine ⟨fun u v huv _ hs => ?_, ?_⟩
    · change Θ _ _ (γ.subpath 0 v) = Θ _ _ (γ.subpath 0 u) * Φ _ _ (γ.subpath u v)
      rw [← h2 _ _ ⟨Path.Homotopy.subpathTransSubpath γ 0 u v⟩, h1, h3 (γ.subpath u v)
        (hs.imp (fun h x => subpath_mem_of_le γ huv h x) fun h x => subpath_mem_of_le γ huv h x)]
    · have := h1 (Path.refl (γ 0)) (Path.refl (γ 0))
      rw [Path.refl_trans_refl] at this
      rw [Path.subpath_self]
      exact mul_eq_left.1 this.symm
  obtain ⟨p1, p10⟩ := pot Ψ hΨ hΨ' h
  obtain ⟨p2, p20⟩ := pot Φ hΦ hΦ' fun _ _ => rfl
  have e := IsPotential.eq hU hV hUV p1 p2 (p10.trans p20.symm) 1
  have e1 : ∀ Θ : ∀ a b : X, Path a b → H, Θ _ _ (γ.subpath 0 1) = Θ _ _ γ := by
    intro Θ
    refine congr_of_forall_eq Θ _ _ fun x => ?_
    change γ (Icc.convexComb 0 1 x) = γ x
    rw [Icc.convexComb_zero_one]
  rwa [e1 Ψ, e1 Φ] at e

end Main

end VanKampen

namespace VanKampen

open MulOpposite

section Group

variable {X : Type*} [TopologicalSpace X] {H : Type*} [Group H] {x₀ : X}

/-- The loop at the base point obtained from a path by joining its end points to the base point
along the paths of the family `η`. -/
noncomputable def conjLoop (η : ∀ x : X, Path x₀ x) {a b : X} (p : Path a b) : Path x₀ x₀ :=
  (η a).trans (p.trans (η b).symm)

/-- The loop obtained from a path inside `s` stays inside `s`, if the paths of the family to the
points of `s` do. -/
theorem conjLoop_mem {η : ∀ x : X, Path x₀ x} {s : Set X} (hη : ∀ x ∈ s, ∀ t, η x t ∈ s)
    {a b : X} {p : Path a b} (hp : ∀ t, p t ∈ s) (t : I) : conjLoop η p t ∈ s :=
  Path.trans_mem (hη a (by simpa using hp 0))
    (Path.trans_mem hp (Path.symm_mem (hη b (by simpa using hp 1)))) t

/-- The restriction to a subspace of the loop obtained from a path, as a composite of restricted
paths. -/
theorem subtypeMk_conjLoop {η : ∀ x : X, Path x₀ x} {s : Set X} (hη : ∀ x ∈ s, ∀ t, η x t ∈ s)
    {a b : X} {p : Path a b} (hp : ∀ t, p t ∈ s) (h : ∀ t, conjLoop η p t ∈ s) :
    (conjLoop η p).subtypeMk h =
      ((η a).subtypeMk (hη a (by simpa using hp 0))).trans ((p.subtypeMk hp).trans
        ((η b).subtypeMk (hη b (by simpa using hp 1))).symm) := by
  have hb : ∀ t, η b t ∈ s := hη b (by simpa using hp 1)
  have e := Path.subtypeMk_trans (η a) (p.trans (η b).symm) (hη a (by simpa using hp 0))
    (Path.trans_mem hp (Path.symm_mem hb)) h
  rw [Path.subtypeMk_trans p (η b).symm hp (Path.symm_mem hb), Path.subtypeMk_symm _ hb] at e
  exact e

/-- The class, in the fundamental group of the subspace `s`, of a loop of `X` inside `s`. -/
noncomputable def loopClass {s : Set X} (hx₀ : x₀ ∈ s) (l : Path x₀ x₀) (hl : ∀ t, l t ∈ s) :
    FundamentalGroup s ⟨x₀, hx₀⟩ :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (l.subtypeMk hl))

/-- The class of the loop obtained from a composite path is the product of the classes of the
loops obtained from the two paths, in the order of the fundamental group. -/
theorem loopClass_conjLoop_trans {η : ∀ x : X, Path x₀ x} {s : Set X} (hx₀ : x₀ ∈ s)
    (hη : ∀ x ∈ s, ∀ t, η x t ∈ s) {a b c : X} {p : Path a b} {q : Path b c}
    (hp : ∀ t, p t ∈ s) (hq : ∀ t, q t ∈ s) :
    loopClass hx₀ (conjLoop η (p.trans q)) (conjLoop_mem hη (Path.trans_mem hp hq)) =
      loopClass hx₀ (conjLoop η q) (conjLoop_mem hη hq) *
        loopClass hx₀ (conjLoop η p) (conjLoop_mem hη hp) := by
  unfold loopClass
  rw [FundamentalGroup.mul_def, subtypeMk_conjLoop hη (Path.trans_mem hp hq),
    subtypeMk_conjLoop hη hp, subtypeMk_conjLoop hη hq, Path.subtypeMk_trans p q hp hq]
  exact Path.Homotopic.Quotient.eq.2 (Path.Homotopic.conj_trans _ _ _ _ _)

/-- Paths that are homotopic inside `s` give loops with the same class. -/
theorem loopClass_conjLoop_congr {η : ∀ x : X, Path x₀ x} {s : Set X} (hx₀ : x₀ ∈ s)
    (hη : ∀ x ∈ s, ∀ t, η x t ∈ s) {a b : X} {p q : Path a b}
    (hp : ∀ t, p t ∈ s) (hq : ∀ t, q t ∈ s) (h : (p.subtypeMk hp).Homotopic (q.subtypeMk hq)) :
    loopClass hx₀ (conjLoop η p) (conjLoop_mem hη hp) =
      loopClass hx₀ (conjLoop η q) (conjLoop_mem hη hq) := by
  unfold loopClass
  rw [subtypeMk_conjLoop hη hp, subtypeMk_conjLoop hη hq]
  exact congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2
    ((Path.Homotopic.refl _).hcomp (h.hcomp (Path.Homotopic.refl _))))


variable {U V : Set X} {hx₀U : x₀ ∈ U} {hx₀V : x₀ ∈ V}

/-- The function on the paths of `X` defined by homomorphisms `f` and `g` on the fundamental
groups of `U` and of `V`: a path inside `U` is closed to a loop along the paths of the family
`η`, and is sent to the value of `f` on the class of this loop; likewise for a path inside `V`
that does not stay in `U`.  The values are taken in the opposite group, because the product of
the fundamental group composes loops from right to left. -/
noncomputable def glue (η : ∀ x : X, Path x₀ x) (hηU : ∀ x ∈ U, ∀ t, η x t ∈ U)
    (hηV : ∀ x ∈ V, ∀ t, η x t ∈ V) (f : FundamentalGroup U ⟨x₀, hx₀U⟩ →* H)
    (g : FundamentalGroup V ⟨x₀, hx₀V⟩ →* H) (a b : X) (p : Path a b) : Hᵐᵒᵖ :=
  haveI : Decidable (∀ t, p t ∈ U) := Classical.propDecidable _
  haveI : Decidable (∀ t, p t ∈ V) := Classical.propDecidable _
  if hp : ∀ t, p t ∈ U then op (f (loopClass hx₀U (conjLoop η p) (conjLoop_mem hηU hp)))
  else if hp' : ∀ t, p t ∈ V then op (g (loopClass hx₀V (conjLoop η p) (conjLoop_mem hηV hp')))
  else 1

variable {η : ∀ x : X, Path x₀ x} {hηU : ∀ x ∈ U, ∀ t, η x t ∈ U}
  {hηV : ∀ x ∈ V, ∀ t, η x t ∈ V} {f : FundamentalGroup U ⟨x₀, hx₀U⟩ →* H}
  {g : FundamentalGroup V ⟨x₀, hx₀V⟩ →* H}

/-- The value of the glued function on a path inside `U`. -/
theorem glue_of_left {a b : X} (p : Path a b) (hp : ∀ t, p t ∈ U) :
    glue η hηU hηV f g a b p = op (f (loopClass hx₀U (conjLoop η p) (conjLoop_mem hηU hp))) :=
  dif_pos hp

/-- The value of the glued function on a path inside `V`, when the two homomorphisms agree on the
loops inside `U ∩ V`. -/
theorem glue_of_right
    (hfg : ∀ (l : Path x₀ x₀) (hU : ∀ t, l t ∈ U) (hV : ∀ t, l t ∈ V),
      f (loopClass hx₀U l hU) = g (loopClass hx₀V l hV))
    {a b : X} (p : Path a b) (hp : ∀ t, p t ∈ V) :
    glue η hηU hηV f g a b p = op (g (loopClass hx₀V (conjLoop η p) (conjLoop_mem hηV hp))) := by
  by_cases hpU : ∀ t, p t ∈ U
  · rw [glue_of_left p hpU, hfg]
  · rw [glue, dif_neg hpU, dif_pos hp]

/-- The glued function is a cocycle on the paths inside `U`. -/
theorem isCocycleOn_glue_left : IsCocycleOn U (glue η hηU hηV f g) := by
  refine ⟨fun p q hp hq => ?_, fun p q hp hq h => ?_⟩
  · rw [glue_of_left _ (Path.trans_mem hp hq), glue_of_left p hp, glue_of_left q hq, ← op_mul,
      ← map_mul, loopClass_conjLoop_trans hx₀U hηU hp hq]
  · rw [glue_of_left p hp, glue_of_left q hq, loopClass_conjLoop_congr hx₀U hηU hp hq h]

/-- The glued function is a cocycle on the paths inside `V`, when the two homomorphisms agree on
the loops inside `U ∩ V`. -/
theorem isCocycleOn_glue_right
    (hfg : ∀ (l : Path x₀ x₀) (hU : ∀ t, l t ∈ U) (hV : ∀ t, l t ∈ V),
      f (loopClass hx₀U l hU) = g (loopClass hx₀V l hV)) :
    IsCocycleOn V (glue η hηU hηV f g) := by
  refine ⟨fun p q hp hq => ?_, fun p q hp hq h => ?_⟩
  · rw [glue_of_right hfg _ (Path.trans_mem hp hq), glue_of_right hfg p hp,
      glue_of_right hfg q hq, ← op_mul, ← map_mul, loopClass_conjLoop_trans hx₀V hηV hp hq]
  · rw [glue_of_right hfg p hp, glue_of_right hfg q hq,
      loopClass_conjLoop_congr hx₀V hηV hp hq h]


/-- Paths from the base point to every point of `X` that stay in `U`, resp. in `V`, whenever their
end point lies there, the path to the base point being constant. -/
theorem exists_connecting_paths (hUV : U ∪ V = univ) (hUc : IsPathConnected U)
    (hVc : IsPathConnected V) (hUVc : IsPathConnected (U ∩ V)) (hx₀U : x₀ ∈ U) (hx₀V : x₀ ∈ V) :
    ∃ η : ∀ x : X, Path x₀ x, (∀ x ∈ U, ∀ t, η x t ∈ U) ∧ (∀ x ∈ V, ∀ t, η x t ∈ V) ∧
      η x₀ = Path.refl x₀ := by
  have hex : ∀ x : X, ∃ p : Path x₀ x,
      (x ∈ U → ∀ t, p t ∈ U) ∧ (x ∈ V → ∀ t, p t ∈ V) ∧ (x = x₀ → ∀ t, p t = x₀) := by
    intro x
    by_cases hx : x = x₀
    · rw [hx]
      exact ⟨Path.refl x₀, fun _ _ => hx₀U, fun _ _ => hx₀V, fun _ _ => rfl⟩
    by_cases hxU : x ∈ U
    · by_cases hxV : x ∈ V
      · have hj : JoinedIn (U ∩ V) x₀ x := hUVc.joinedIn x₀ ⟨hx₀U, hx₀V⟩ x ⟨hxU, hxV⟩
        exact ⟨hj.somePath, fun _ t => (hj.somePath_mem t).1, fun _ t => (hj.somePath_mem t).2,
          fun h => absurd h hx⟩
      · have hj : JoinedIn U x₀ x := hUc.joinedIn x₀ hx₀U x hxU
        exact ⟨hj.somePath, fun _ t => hj.somePath_mem t, fun h => absurd h hxV,
          fun h => absurd h hx⟩
    · have hxV : x ∈ V := by
        have : x ∈ U ∪ V := by rw [hUV]; trivial
        exact this.resolve_left hxU
      have hj : JoinedIn V x₀ x := hVc.joinedIn x₀ hx₀V x hxV
      exact ⟨hj.somePath, fun h => absurd h hxU, fun _ t => hj.somePath_mem t,
        fun h => absurd h hx⟩
  choose η hηU hηV hη₀ using hex
  exact ⟨η, fun x hx => hηU x hx, fun x hx => hηV x hx, Path.ext (funext (hη₀ x₀ rfl))⟩

/-- If the path of the family to the base point is constant, the loop obtained from a loop at the
base point has the same class as that loop. -/
theorem loopClass_conjLoop_of_refl {η : ∀ x : X, Path x₀ x} {s : Set X} (hx₀ : x₀ ∈ s)
    (hη : ∀ x ∈ s, ∀ t, η x t ∈ s) (hη₀ : η x₀ = Path.refl x₀) (l : Path x₀ x₀)
    (hl : ∀ t, l t ∈ s) :
    loopClass hx₀ (conjLoop η l) (conjLoop_mem hη hl) = loopClass hx₀ l hl := by
  have e : ∀ (A : Path x₀ x₀) (hA : ∀ t, A t ∈ s), A = Path.refl x₀ →
      ((A.subtypeMk hA).trans ((l.subtypeMk hl).trans (A.subtypeMk hA).symm)).Homotopic
        (l.subtypeMk hl) := by
    rintro A hA rfl
    exact Path.Homotopic.refl_conj _
  unfold loopClass
  rw [subtypeMk_conjLoop hη hl]
  exact congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2 (e _ _ hη₀))

end Group

end VanKampen

namespace FundamentalGroup

open VanKampen MulOpposite

variable {X : Type*} [TopologicalSpace X] {H : Type*} [Group H] {U V : Set X} {x₀ : X}

/-- **The Seifert-van Kampen theorem.**  Let the space `X` be the union of two open
path-connected subsets `U` and `V` with path-connected intersection, and let `x₀` be a point of
`U ∩ V`.  Two homomorphisms from the fundamental groups of `U` and of `V` at `x₀` to a group `H`
that agree on the fundamental group of `U ∩ V` extend in exactly one way to a homomorphism from
the fundamental group of `X`. -/
theorem existsUnique_monoidHom_of_isOpen_union (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = univ) (hUc : IsPathConnected U) (hVc : IsPathConnected V)
    (hUVc : IsPathConnected (U ∩ V)) (hx₀U : x₀ ∈ U) (hx₀V : x₀ ∈ V)
    (f : FundamentalGroup U ⟨x₀, hx₀U⟩ →* H) (g : FundamentalGroup V ⟨x₀, hx₀V⟩ →* H)
    (hfg : ∀ c : FundamentalGroup ↥(U ∩ V) ⟨x₀, hx₀U, hx₀V⟩,
      f (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_left) _ c) =
        g (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_right) _ c)) :
    ∃! h : FundamentalGroup X x₀ →* H,
      h.comp (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ ⟨x₀, hx₀U⟩) = f ∧
        h.comp (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ ⟨x₀, hx₀V⟩) = g := by
  obtain ⟨η, hηU, hηV, hη₀⟩ := exists_connecting_paths hUV hUc hVc hUVc hx₀U hx₀V
  have hfg' : ∀ (l : Path x₀ x₀) (hlU : ∀ t, l t ∈ U) (hlV : ∀ t, l t ∈ V),
      f (loopClass hx₀U l hlU) = g (loopClass hx₀V l hlV) := fun l hlU hlV =>
    hfg (loopClass (s := U ∩ V) ⟨hx₀U, hx₀V⟩ l fun t => ⟨hlU t, hlV t⟩)
  have hcU : IsCocycleOn U (glue η hηU hηV f g) := isCocycleOn_glue_left
  have hcV : IsCocycleOn V (glue η hηU hηV f g) := isCocycleOn_glue_right hfg'
  obtain ⟨Ψ, hΨ1, hΨ2, hΨ3⟩ := exists_extension hU hV hUV hcU hcV
  -- the value of the cocycle on a loop at the base point
  have hconj : ∀ l : Path x₀ x₀, (conjLoop η l).Homotopic l := by
    intro l
    unfold conjLoop
    rw [hη₀]
    exact Path.Homotopic.refl_conj l
  have hloopU : ∀ l : Path (⟨x₀, hx₀U⟩ : U) ⟨x₀, hx₀U⟩,
      glue η hηU hηV f g _ _ (l.map continuous_subtype_val) =
        op (f (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l))) := by
    intro l
    rw [glue_of_left _ fun t => (l t).2]
    exact congrArg (fun c => op (f c))
      (loopClass_conjLoop_of_refl hx₀U hηU hη₀ (l.map continuous_subtype_val) fun t => (l t).2)
  have hloopV : ∀ l : Path (⟨x₀, hx₀V⟩ : V) ⟨x₀, hx₀V⟩,
      glue η hηU hηV f g _ _ (l.map continuous_subtype_val) =
        op (g (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l))) := by
    intro l
    rw [glue_of_right hfg' _ fun t => (l t).2]
    exact congrArg (fun c => op (g c))
      (loopClass_conjLoop_of_refl hx₀V hηV hη₀ (l.map continuous_subtype_val) fun t => (l t).2)
  -- the glued homomorphism
  let hfun : FundamentalGroup X x₀ → H := fun c =>
    Quotient.liftOn c (fun l : Path x₀ x₀ => (Ψ _ _ l).unop)
      fun l l' hl => congrArg unop (hΨ3 l l' hl)
  have hmul : ∀ c c', hfun (c * c') = hfun c * hfun c' := by
    intro c c'
    induction c using Quotient.inductionOn with | _ l =>
    induction c' using Quotient.inductionOn with | _ l' =>
    change (Ψ _ _ (l'.trans l)).unop = (Ψ _ _ l).unop * (Ψ _ _ l').unop
    rw [hΨ2, unop_mul]
  refine ⟨MonoidHom.mk' hfun hmul, ⟨?_, ?_⟩, ?_⟩
  · refine MonoidHom.ext fun c => ?_
    induction c using Quotient.inductionOn with | _ l =>
    change (Ψ _ _ (l.map continuous_subtype_val)).unop = _
    rw [hΨ1 _ (Or.inl fun t => (l t).2), hloopU l, unop_op]
    rfl
  · refine MonoidHom.ext fun c => ?_
    induction c using Quotient.inductionOn with | _ l =>
    change (Ψ _ _ (l.map continuous_subtype_val)).unop = _
    rw [hΨ1 _ (Or.inr fun t => (l t).2), hloopV l, unop_op]
    rfl
  · rintro h' ⟨hf', hg'⟩
    let Ψ' : ∀ a b : X, Path a b → Hᵐᵒᵖ := fun a b p =>
      op (h' (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (conjLoop η p))))
    have hΨ'2 : ∀ {a b c : X} (p : Path a b) (q : Path b c),
        Ψ' _ _ (p.trans q) = Ψ' _ _ p * Ψ' _ _ q := by
      intro a b c p q
      change op (h' (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        (conjLoop η (p.trans q))))) =
        op (h' (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (conjLoop η p)))) *
          op (h' (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (conjLoop η q))))
      rw [← op_mul, ← map_mul, FundamentalGroup.mul_def]
      exact congrArg (fun c => op (h' c))
        (Path.Homotopic.Quotient.eq.2 (Path.Homotopic.conj_trans _ _ _ _ _))
    have hΨ'3 : ∀ {a b : X} (p q : Path a b), p.Homotopic q → Ψ' _ _ p = Ψ' _ _ q := by
      intro a b p q hpq
      exact congrArg (fun c => op (h' (FundamentalGroup.fromPath c)))
        (Path.Homotopic.Quotient.eq.2
          ((Path.Homotopic.refl _).hcomp (hpq.hcomp (Path.Homotopic.refl _))))
    have hΨ'1 : ∀ {a b : X} (p : Path a b), ((∀ t, p t ∈ U) ∨ ∀ t, p t ∈ V) →
        Ψ' _ _ p = Ψ _ _ p := by
      intro a b p hp
      rw [hΨ1 p hp]
      rcases hp with hp | hp
      · rw [glue_of_left p hp, ← hf']
        rfl
      · rw [glue_of_right hfg' p hp, ← hg']
        rfl
    have key := fun (l : Path x₀ x₀) => extension_unique hU hV hUV hΨ'2 hΨ'3 hΨ2 hΨ3 hΨ'1 l
    refine MonoidHom.ext fun c => ?_
    induction c using Quotient.inductionOn with | _ l =>
    change h' (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) = (Ψ _ _ l).unop
    rw [← key l]
    change _ = h' (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (conjLoop η l)))
    rw [Path.Homotopic.Quotient.eq.2 (hconj l)]

end FundamentalGroup
