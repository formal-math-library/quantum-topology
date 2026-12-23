/-
Values of a cocycle on the paths inside a subset on the segments of a curve.
-/
import Canon.Lemmas.FundamentalGroup.CocycleUnion
import Canon.Lemmas.FundamentalGroup.SegValue

/-!
# Values of a cocycle on the segments of a curve

Let `Ψ` be a function on the paths of a space `X` with values in a group.  For a curve
`F : ℝ → X` and real numbers `a` and `b`, `VanKampen.segOn Ψ F a b` is the value of `Ψ` on the
path `t ↦ F (a + t (b - a))`, provided that `F` is continuous on the segment between `a` and
`b`, and `1` otherwise.

If `Ψ` is a cocycle on the paths inside a subset `U` (`VanKampen.IsCocycleOn`), these values
satisfy, for curves inside `U`, the rule of Chasles and do not change under reparametrisation.
No base point and no connectedness are needed: this is the form for cocycles of the values
`FundamentalGroup.segValue` of a homomorphism of a fundamental group.

## Main definitions and results

* `VanKampen.segOn Ψ F a b`: the value on the segment of `F` from `a` to `b`.
* `VanKampen.segOn_eq_of_forall_eq`: two functions on paths which agree on the paths inside a
  set have the same values on the segments of a curve inside the set.
* `VanKampen.IsCocycleOn.segOn_comp_eq_of_convex`: two curves in a convex set with the same end
  points have the same value after composition with a map of the set into `U`.
* `VanKampen.IsCocycleOn.segOn_comp_mul_segOn_comp`: the triangle relation in a convex set.
* `VanKampen.IsCocycleOn.segOn_mul_segOn`: the rule of Chasles.
* `VanKampen.IsCocycleOn.segOn_comp`: reparametrisation.
* `VanKampen.IsCocycleOn.exists_potential_of_loops`: a cocycle inside `U` which is trivial on the
  loops inside `U` is a coboundary.
-/

open Set unitInterval

namespace VanKampen

open FundamentalGroup (segPath add_mul_sub_mem_uIcc)

variable {X : Type*} [TopologicalSpace X] {H : Type*} [Group H]

/-- The value of a function `Ψ` on the paths of `X` on the segment from `a` to `b` of a curve
`F : ℝ → X`: the value of `Ψ` on the path `t ↦ F (a + t (b - a))`, and `1` if `F` is not
continuous on the segment between `a` and `b`. -/
noncomputable def segOn (Ψ : ∀ a b : X, Path a b → H) (F : ℝ → X) (a b : ℝ) : H :=
  open Classical in
  if h : ContinuousOn F (uIcc a b) then Ψ _ _ (segPath F a b h) else 1

variable (Ψ : ∀ a b : X, Path a b → H)

/-- The value on a segment on which the curve is continuous is the value on its path. -/
theorem segOn_eq {F : ℝ → X} {a b : ℝ} (h : ContinuousOn F (uIcc a b)) :
    segOn Ψ F a b = Ψ _ _ (segPath F a b h) :=
  dif_pos h

/-- The value on a segment depends only on the curve on the segment. -/
theorem segOn_congr {F G : ℝ → X} {a b : ℝ} (h : EqOn F G (uIcc a b)) :
    segOn Ψ F a b = segOn Ψ G a b := by
  by_cases hF : ContinuousOn F (uIcc a b)
  · have hG : ContinuousOn G (uIcc a b) := hF.congr h.symm
    rw [segOn_eq Ψ hF, segOn_eq Ψ hG]
    exact congr_of_forall_eq Ψ _ _ fun t => h (add_mul_sub_mem_uIcc a b t)
  · have hG : ¬ContinuousOn G (uIcc a b) := fun hG => hF (hG.congr h)
    rw [segOn, segOn, dif_neg hF, dif_neg hG]

/-- The value on the segment from `0` to `1` of a curve which is a path on the unit interval is
the value on the path. -/
theorem segOn_zero_one_eq {F : ℝ → X} {x y : X} (p : Path x y) (h : ∀ t : I, p t = F t) :
    segOn Ψ F 0 1 = Ψ _ _ p := by
  have hF : ContinuousOn F (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one, continuousOn_iff_continuous_domRestrict]
    exact p.continuous.congr h
  rw [segOn_eq Ψ hF]
  refine congr_of_forall_eq Ψ _ _ fun t => ?_
  change F (0 + (t : ℝ) * (1 - 0)) = p t
  rw [h t, sub_zero, mul_one, zero_add]

/-- Two functions on paths with the same values on the paths inside a set `V` have the same
value on every segment along which a curve stays in `V`. -/
theorem segOn_eq_of_forall_eq {Ψ Ψ' : ∀ a b : X, Path a b → H} {V : Set X}
    (h : ∀ {a b : X} (p : Path a b), (∀ t, p t ∈ V) → Ψ _ _ p = Ψ' _ _ p) {F : ℝ → X} {a b : ℝ}
    (hF : MapsTo F (uIcc a b) V) : segOn Ψ F a b = segOn Ψ' F a b := by
  by_cases hc : ContinuousOn F (uIcc a b)
  · rw [segOn_eq Ψ hc, segOn_eq Ψ' hc]
    exact h _ fun t => hF (add_mul_sub_mem_uIcc a b t)
  · rw [segOn, segOn, dif_neg hc, dif_neg hc]

variable {Ψ} {U : Set X}

/-- **A cocycle which is trivial on loops is a coboundary.**  A cocycle on the paths inside `U`
which takes the value `1` on every loop inside `U` is given by a potential: there is a function
`u` on the space such that the value on every path inside `U` from `a` to `b` is
`(u a)⁻¹ * u b`. -/
theorem IsCocycleOn.exists_potential_of_loops (hΨ : IsCocycleOn U Ψ)
    (hloop : ∀ {a : X} (p : Path a a), (∀ t, p t ∈ U) → Ψ _ _ p = 1) :
    ∃ u : X → H, ∀ {a b : X} (p : Path a b), (∀ t, p t ∈ U) → Ψ _ _ p = (u a)⁻¹ * u b := by
  classical
  -- a base point in the path component in `U` of every point of `U`
  let c : X → X := fun x => @Classical.epsilon X ⟨x⟩ fun y => JoinedIn U x y
  have hc : ∀ x, x ∈ U → JoinedIn U x (c x) := fun x hx =>
    @Classical.epsilon_spec X (fun y => JoinedIn U x y) ⟨x, JoinedIn.refl hx⟩
  have hcc : ∀ a b, JoinedIn U a b → c a = c b := by
    intro a b hab
    have hP : (fun y => JoinedIn U a y) = fun y => JoinedIn U b y :=
      funext fun y => propext ⟨fun h => hab.symm.trans h, fun h => hab.trans h⟩
    simp only [c, hP]
  -- the potential: the value on a path from the base point
  let u : X → H := fun x => if hx : x ∈ U then Ψ _ _ (hc x hx).symm.somePath else 1
  refine ⟨u, fun {a b} p hp => ?_⟩
  have ha : a ∈ U := by simpa using hp 0
  have hb : b ∈ U := by simpa using hp 1
  have hab : c a = c b := hcc a b ⟨p, hp⟩
  set γa : Path (c a) a := (hc a ha).symm.somePath with hγa
  set γb : Path (c b) b := (hc b hb).symm.somePath with hγb
  have hγaU : ∀ t, γa t ∈ U := (hc a ha).symm.somePath_mem
  have hγbU : ∀ t, γb t ∈ U := (hc b hb).symm.somePath_mem
  have hua : u a = Ψ _ _ γa := dif_pos ha
  have hub : u b = Ψ _ _ γb := dif_pos hb
  -- the loop through `p` and the loop along the path to `b` and back
  have hsU : ∀ t, (γb.symm.cast rfl hab) t ∈ U := fun t => Path.symm_mem hγbU t
  have h1 : Ψ _ _ γa * Ψ _ _ p * Ψ _ _ (γb.symm.cast rfl hab) = 1 := by
    rw [← hΨ.1 γa p hγaU hp, ← hΨ.1 (γa.trans p) _ (Path.trans_mem hγaU hp) hsU]
    exact hloop _ (Path.trans_mem (Path.trans_mem hγaU hp) hsU)
  have h2 : Ψ _ _ γb * Ψ _ _ γb.symm = 1 := by
    rw [← hΨ.1 γb γb.symm hγbU (Path.symm_mem hγbU)]
    exact hloop _ (Path.trans_mem hγbU (Path.symm_mem hγbU))
  have h3 : Ψ _ _ (γb.symm.cast rfl hab) = Ψ _ _ γb.symm :=
    congr_of_forall_eq Ψ _ _ fun t => rfl
  rw [h3, eq_inv_of_mul_eq_one_right h2, mul_inv_eq_one] at h1
  rw [hua, hub, ← h1, inv_mul_cancel_left]

section Convex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Let `g` be a map that is continuous on a convex set `K` of a normed space and sends it into
`U`, and let `c` be a curve that is continuous on the segment between `a` and `b` and takes its
values in `K` there.  The value of a cocycle inside `U` on the segment from `a` to `b` of the
curve `g ∘ c` is its value on the image under `g` of any path in `K` from `c a` to `c b`. -/
theorem IsCocycleOn.segOn_comp_eq_map (hΨ : IsCocycleOn U Ψ) {K : Set E} (hK : Convex ℝ K)
    {g : E → X} (hg : ContinuousOn g K) (hgU : MapsTo g K U) {c : ℝ → E} {a b : ℝ}
    (hc : ContinuousOn c (uIcc a b)) (hm : MapsTo c (uIcc a b) K) {x y : ↥K} (P : Path x y)
    (hx : (x : E) = c a) (hy : (y : E) = c b) :
    segOn Ψ (fun t => g (c t)) a b =
      Ψ _ _ (P.map (continuousOn_iff_continuous_domRestrict.1 hg)) := by
  have hne : K.Nonempty := ⟨x, x.2⟩
  have := hK.contractibleSpace hne
  obtain ⟨x, hxK⟩ := x
  obtain ⟨y, hyK⟩ := y
  simp only at hx hy
  subst hx hy
  let P₁ : Path (⟨c a, hxK⟩ : ↥K) ⟨c b, hyK⟩ :=
    { toFun := fun t => ⟨c (a + (t : ℝ) * (b - a)), hm (add_mul_sub_mem_uIcc a b t)⟩
      continuous_toFun := (hc.comp_continuous (by fun_prop)
        (add_mul_sub_mem_uIcc a b)).subtype_mk _
      source' := by simp
      target' := by simp }
  let g' : C(↥K, X) := ⟨K.domRestrict g, continuousOn_iff_continuous_domRestrict.1 hg⟩
  have h1 : Ψ _ _ (P.map g'.continuous) = Ψ _ _ (P₁.map g'.continuous) :=
    hΨ.map_eq g' (fun z => hgU z.2) P P₁
  have hgc : ContinuousOn (fun t => g (c t)) (uIcc a b) := hg.comp hc hm
  rw [segOn_eq Ψ hgc]
  refine Eq.trans ?_ h1.symm
  exact congr_of_forall_eq Ψ _ _ fun t => rfl

/-- Two curves in a convex set `K` with the same end points have the same value after
composition with a map that is continuous on `K` and sends it into `U`. -/
theorem IsCocycleOn.segOn_comp_eq_of_convex (hΨ : IsCocycleOn U Ψ) {K : Set E}
    (hK : Convex ℝ K) {g : E → X} (hg : ContinuousOn g K) (hgU : MapsTo g K U)
    {c₁ c₂ : ℝ → E} {a b a' b' : ℝ} (h₁ : ContinuousOn c₁ (uIcc a b))
    (h₂ : ContinuousOn c₂ (uIcc a' b')) (m₁ : MapsTo c₁ (uIcc a b) K)
    (m₂ : MapsTo c₂ (uIcc a' b') K) (h0 : c₁ a = c₂ a') (h1 : c₁ b = c₂ b') :
    segOn Ψ (fun t => g (c₁ t)) a b = segOn Ψ (fun t => g (c₂ t)) a' b' := by
  have hxK : c₁ a ∈ K := m₁ left_mem_uIcc
  have hyK : c₁ b ∈ K := m₁ right_mem_uIcc
  have := hK.contractibleSpace ⟨_, hxK⟩
  let P : Path (⟨c₁ a, hxK⟩ : ↥K) ⟨c₁ b, hyK⟩ := PathConnectedSpace.somePath _ _
  rw [hΨ.segOn_comp_eq_map hK hg hgU h₁ m₁ P rfl rfl,
    hΨ.segOn_comp_eq_map hK hg hgU h₂ m₂ P h0 h1]

/-- **The triangle relation in a convex set.**  For three curves in a convex set `K`, the second
starting where the first ends and the third joining the beginning of the first to the end of the
second, the values after composition with a map of `K` into `U` multiply. -/
theorem IsCocycleOn.segOn_comp_mul_segOn_comp (hΨ : IsCocycleOn U Ψ) {K : Set E}
    (hK : Convex ℝ K) {g : E → X} (hg : ContinuousOn g K) (hgU : MapsTo g K U)
    {c₁ c₂ c₃ : ℝ → E} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ} (h₁ : ContinuousOn c₁ (uIcc a₁ b₁))
    (h₂ : ContinuousOn c₂ (uIcc a₂ b₂)) (h₃ : ContinuousOn c₃ (uIcc a₃ b₃))
    (m₁ : MapsTo c₁ (uIcc a₁ b₁) K) (m₂ : MapsTo c₂ (uIcc a₂ b₂) K)
    (m₃ : MapsTo c₃ (uIcc a₃ b₃) K) (h12 : c₁ b₁ = c₂ a₂) (h13 : c₁ a₁ = c₃ a₃)
    (h23 : c₂ b₂ = c₃ b₃) :
    segOn Ψ (fun t => g (c₁ t)) a₁ b₁ * segOn Ψ (fun t => g (c₂ t)) a₂ b₂ =
      segOn Ψ (fun t => g (c₃ t)) a₃ b₃ := by
  have hxK : c₁ a₁ ∈ K := m₁ left_mem_uIcc
  have hyK : c₁ b₁ ∈ K := m₁ right_mem_uIcc
  have hzK : c₂ b₂ ∈ K := m₂ right_mem_uIcc
  have := hK.contractibleSpace ⟨_, hxK⟩
  let P : Path (⟨c₁ a₁, hxK⟩ : ↥K) ⟨c₁ b₁, hyK⟩ := PathConnectedSpace.somePath _ _
  let Q : Path (⟨c₁ b₁, hyK⟩ : ↥K) ⟨c₂ b₂, hzK⟩ := PathConnectedSpace.somePath _ _
  rw [hΨ.segOn_comp_eq_map hK hg hgU h₁ m₁ P rfl rfl,
    hΨ.segOn_comp_eq_map hK hg hgU h₂ m₂ Q h12 rfl,
    hΨ.segOn_comp_eq_map hK hg hgU h₃ m₃ (P.trans Q) h13 h23, Path.map_trans]
  exact (hΨ.1 _ _ (fun t => hgU (P t).2) fun t => hgU (Q t).2).symm

end Convex

section Line

variable {F : ℝ → X} {s : Set ℝ} {a b c : ℝ}

/-- **The rule of Chasles** for the values of a cocycle inside `U` on the segments of a curve
that is continuous on an interval containing `a`, `b` and `c` and sends it into `U`. -/
theorem IsCocycleOn.segOn_mul_segOn (hΨ : IsCocycleOn U Ψ) (hs : s.OrdConnected)
    (hF : ContinuousOn F s) (hFU : MapsTo F s U) (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) :
    segOn Ψ F a b * segOn Ψ F b c = segOn Ψ F a c :=
  hΨ.segOn_comp_mul_segOn_comp (c₁ := id) (c₂ := id) (c₃ := id) hs.convex hF hFU
    continuousOn_id continuousOn_id continuousOn_id (fun _ ht => hs.uIcc_subset ha hb ht)
    (fun _ ht => hs.uIcc_subset hb hc ht) (fun _ ht => hs.uIcc_subset ha hc ht) rfl rfl rfl

/-- The value of a cocycle inside `U` on a segment reduced to a point of `U` is `1`. -/
theorem IsCocycleOn.segOn_self (hΨ : IsCocycleOn U Ψ) (ha : F a ∈ U) : segOn Ψ F a a = 1 := by
  have h : ContinuousOn F (uIcc a a) := by
    rw [uIcc_self]
    exact continuousOn_singleton F a
  rw [segOn_eq Ψ h]
  refine hΨ.of_forall_eq_const ha _ fun t => ?_
  change F (a + (t : ℝ) * (a - a)) = F a
  rw [sub_self, mul_zero, add_zero]

/-- **Reparametrisation.**  Let `F` be continuous on an interval `s` and send it into `U`, and
let `θ` be continuous on the segment between `a` and `b` with values in `s` there.  The value of
a cocycle inside `U` on the segment from `a` to `b` of `F ∘ θ` is its value on the segment from
`θ a` to `θ b` of `F`. -/
theorem IsCocycleOn.segOn_comp (hΨ : IsCocycleOn U Ψ) (hs : s.OrdConnected)
    (hF : ContinuousOn F s) (hFU : MapsTo F s U) {θ : ℝ → ℝ} (hθ : ContinuousOn θ (uIcc a b))
    (hm : MapsTo θ (uIcc a b) s) :
    segOn Ψ (fun t => F (θ t)) a b = segOn Ψ F (θ a) (θ b) :=
  hΨ.segOn_comp_eq_of_convex (c₂ := id) hs.convex hF hFU hθ continuousOn_id hm
    (fun _ ht => hs.uIcc_subset (hm left_mem_uIcc) (hm right_mem_uIcc) ht) rfl rfl

end Line

end VanKampen
