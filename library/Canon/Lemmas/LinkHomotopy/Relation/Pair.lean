/-
Configurations with two moving strands.
-/
import Canon.Lemmas.LinkHomotopy.ClassGroup
import Canon.Lemmas.LinkHomotopy.Relation.Algebra

/-!
# Configurations with two moving strands

Configurations in which all strands but two are vertical are given by the two paths.  Moving one
of the paths off the other and off the vertical lines does not change the class.  A path made of
vertical pieces and horizontal loops is handled with the operations below.

## Main definitions and results

* `LinkHomotopy.Relation.up`: a path of the plane, raised at constant speed.
* `LinkHomotopy.Relation.levelLoop`: a loop at one level, joined to a base level by a column.
* `LinkHomotopy.Relation.IsPair`, `IsPair.cls`: the class of a pair of paths.
* `IsPair.cls_congr_left`, `IsPair.cls_congr_right`: moving one path off the other.
-/

open Set Function
open scoped unitInterval
open DiscStringLink (openDisc centres cylinder)

noncomputable section

namespace LinkHomotopy.Relation

/-! ### Raised paths -/

/-- A path of the plane, raised from the height `h₀` to the height `h₁` at constant speed. -/
def up {a b : ℂ} (f : Path a b) (h₀ h₁ : ℝ) : Path ((a, h₀) : ℂ × ℝ) (b, h₁) where
  toFun t := (f t, (1 - (t : ℝ)) * h₀ + t * h₁)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

/-- The value of a raised path. -/
theorem up_apply {a b : ℂ} (f : Path a b) (h₀ h₁ : ℝ) (t : I) :
    up f h₀ h₁ t = (f t, (1 - (t : ℝ)) * h₀ + t * h₁) :=
  rfl

/-- Points of a raised path: over the plane path, between the two heights. -/
theorem up_mem {a b : ℂ} {f : Path a b} {h₀ h₁ : ℝ} {X : Set (ℂ × ℝ)} {C : Set ℝ}
    (hC : Convex ℝ C) (h0 : h₀ ∈ C) (h1 : h₁ ∈ C) (h : ∀ t, ∀ y ∈ C, ((f t, y) : ℂ × ℝ) ∈ X)
    (t : I) : up f h₀ h₁ t ∈ X :=
  h t _ (hC h0 h1 (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel 1 _))

/-- Paths with the same horizontal part are homotopic inside a set that contains the vertical
segments between them. -/
theorem homotopicIn_of_fst_eq {a b : ℂ × ℝ} {q q' : Path a b} {X : Set (ℂ × ℝ)}
    (he : ∀ t, (q t).1 = (q' t).1)
    (h : ∀ t, ∀ y ∈ segment ℝ (q t).2 (q' t).2, (((q t).1, y) : ℂ × ℝ) ∈ X) :
    q.HomotopicIn X q' := by
  refine Path.HomotopicIn.of_segment fun t => ?_
  rintro _ ⟨α, β, hα, hβ, hαβ, rfl⟩
  have e : (α • q t + β • q' t).1 = (q t).1 := by
    rw [Prod.fst_add, Prod.smul_fst, Prod.smul_fst, ← he t, ← add_smul, hαβ, one_smul]
  have := h t (α • (q t).2 + β • (q' t).2) ⟨α, β, hα, hβ, hαβ, rfl⟩
  rwa [← e, show ((α • q t + β • q' t).1, α • (q t).2 + β • (q' t).2) = α • q t + β • q' t from
    Prod.ext rfl (by simp)] at this

/-- Vertical pieces of one line compose. -/
theorem up_refl_trans_homotopicIn {c : ℂ} {X : Set (ℂ × ℝ)} {C : Set ℝ} (hC : Convex ℝ C)
    (h : ∀ y ∈ C, ((c, y) : ℂ × ℝ) ∈ X) {h₀ h₁ h₂ : ℝ} (m0 : h₀ ∈ C) (m1 : h₁ ∈ C)
    (m2 : h₂ ∈ C) :
    ((up (Path.refl c) h₀ h₁).trans (up (Path.refl c) h₁ h₂)).HomotopicIn X
      (up (Path.refl c) h₀ h₂) := by
  have hK : Convex ℝ ({c} ×ˢ C) := (convex_singleton c).prod hC
  refine Path.HomotopicIn.of_convex hK ?_ (Path.trans_mem ?_ ?_) ?_
  · rintro ⟨x, y⟩ ⟨rfl, hy⟩
    exact h y hy
  all_goals exact up_mem hC ‹_› ‹_› fun t y hy => ⟨rfl, hy⟩

/-- A loop at the level `h`, joined to the level `h₀` by the column over its base point. -/
def levelLoop {c : ℂ} (h₀ h : ℝ) (l : Path c c) : Path ((c, h₀) : ℂ × ℝ) (c, h₀) :=
  ((up (Path.refl c) h₀ h).trans (up l h h)).trans (up (Path.refl c) h h₀)

/-- Where a loop at a level lies. -/
theorem levelLoop_mem {c : ℂ} {h₀ h : ℝ} {l : Path c c} {X : Set (ℂ × ℝ)}
    (hc : ∀ y ∈ segment ℝ h₀ h, ((c, y) : ℂ × ℝ) ∈ X) (hl : ∀ t, ((l t, h) : ℂ × ℝ) ∈ X) (t : I) :
    levelLoop h₀ h l t ∈ X := by
  refine Path.trans_mem (Path.trans_mem ?_ ?_) ?_ t
  · exact up_mem (convex_segment h₀ h) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
      fun _ y hy => hc y hy
  · exact fun t => by simpa [up_apply, ← add_mul] using hl t
  · exact up_mem (convex_segment h₀ h) (right_mem_segment ℝ _ _) (left_mem_segment ℝ _ _)
      fun _ y hy => hc y hy

/-- A family of loops at moving levels joins its ends. -/
theorem levelLoop_slide {c : ℂ} {h₀ : ℝ} {X : Set (ℂ × ℝ)} {L : I → Path c c} {H : I → ℝ}
    (hL : Continuous fun z : I × I => L z.1 z.2) (hH : Continuous H)
    (hc : ∀ u, ∀ y ∈ segment ℝ h₀ (H u), ((c, y) : ℂ × ℝ) ∈ X)
    (hl : ∀ u t, ((L u t, H u) : ℂ × ℝ) ∈ X) :
    (levelLoop h₀ (H 0) (L 0)).HomotopicIn X (levelLoop h₀ (H 1) (L 1)) := by
  have hF : Continuous fun z : I × I => levelLoop h₀ (H z.1) (L z.1) z.2 := by
    refine Path.trans_continuous_family (a := fun _ : I => ((c, h₀) : ℂ × ℝ))
      (b := fun u => (c, H u)) (c := fun _ => (c, h₀))
      (fun u => (up (Path.refl c) h₀ (H u)).trans (up (L u) (H u) (H u))) ?_
      (fun u => up (Path.refl c) (H u) h₀) ?_
    · refine Path.trans_continuous_family (a := fun _ : I => ((c, h₀) : ℂ × ℝ))
        (b := fun u => (c, H u)) (c := fun u => (c, H u))
        (fun u => up (Path.refl c) h₀ (H u)) ?_ (fun u => up (L u) (H u) (H u)) ?_
      · show Continuous fun z : I × I => (c, (1 - (z.2 : ℝ)) * h₀ + z.2 * H z.1)
        fun_prop
      · show Continuous fun z : I × I => (L z.1 z.2, (1 - (z.2 : ℝ)) * H z.1 + z.2 * H z.1)
        fun_prop
    · show Continuous fun z : I × I => (c, (1 - (z.2 : ℝ)) * H z.1 + z.2 * h₀)
      fun_prop
  exact Path.HomotopicIn.of_homotopy
    { toFun := fun z => levelLoop h₀ (H z.1) (L z.1) z.2
      continuous_toFun := hF
      map_zero_left := fun t => rfl
      map_one_left := fun t => rfl
      prop' := fun u t ht => by rcases ht with rfl | rfl <;> simp }
    fun z => levelLoop_mem (hc z.1) (hl z.1) z.2

/-- Homotopic loops at one level. -/
theorem levelLoop_congr {c : ℂ} {h₀ h : ℝ} {l l' : Path c c} {X : Set (ℂ × ℝ)} {A : Set ℂ}
    (hc : ∀ y ∈ segment ℝ h₀ h, ((c, y) : ℂ × ℝ) ∈ X)
    (hA : ∀ z ∈ A, ((z, h) : ℂ × ℝ) ∈ X) (hll : l.HomotopicIn A l') :
    (levelLoop h₀ h l).HomotopicIn X (levelLoop h₀ h l') := by
  obtain ⟨F, hF⟩ := hll.exists_homotopy
  have h1 := levelLoop_slide (X := X) (H := fun _ => h) (L := fun u => F.eval u) (h₀ := h₀)
    F.continuous continuous_const (fun _ => hc) fun u t => hA _ (hF (u, t))
  simpa using h1

/-- Loops at one level compose. -/
theorem levelLoop_trans {c : ℂ} {h₀ h : ℝ} {l l' : Path c c} {X : Set (ℂ × ℝ)}
    (hc : ∀ y ∈ segment ℝ h₀ h, ((c, y) : ℂ × ℝ) ∈ X) (hl : ∀ t, ((l t, h) : ℂ × ℝ) ∈ X)
    (hl' : ∀ t, ((l' t, h) : ℂ × ℝ) ∈ X) :
    ((levelLoop h₀ h l).trans (levelLoop h₀ h l')).HomotopicIn X
      (levelLoop h₀ h (l.trans l')) := by
  have ml := left_mem_segment ℝ h₀ h
  have mr := right_mem_segment ℝ h₀ h
  have hv : ∀ {x y : ℝ}, x ∈ segment ℝ h₀ h → y ∈ segment ℝ h₀ h →
      ∀ t, up (Path.refl c) x y t ∈ X := fun hx hy =>
    up_mem (convex_segment h₀ h) hx hy fun _ y hy => hc y hy
  have hlev : ∀ {m : Path c c}, (∀ t, ((m t, h) : ℂ × ℝ) ∈ X) → ∀ t, up m h h t ∈ X :=
    fun hm t => by simpa [up_apply, ← add_mul] using hm t
  have hA := hv ml mr
  have hB := hv mr ml
  have e : up (l.trans l') h h = (up l h h).trans (up l' h h) := by
    refine Path.ext (funext fun t => ?_)
    simp only [up_apply, Path.trans_apply]
    split_ifs <;> exact Prod.ext rfl (by ring)
  have hloop : ((up (Path.refl c) h h₀).trans (up (Path.refl c) h₀ h)).HomotopicIn X
      (Path.refl ((c, h) : ℂ × ℝ)) :=
    (up_refl_trans_homotopicIn (convex_segment h₀ h) hc mr ml mr).trans
      (Path.HomotopicIn.of_segment fun t => by
        simpa [up_apply, ← add_mul] using hc h mr)
  unfold levelLoop
  rw [e]
  -- flatten and cancel the middle column
  refine (Path.HomotopicIn.assoc (Path.trans_mem hA (hlev hl)) hB
    (Path.trans_mem (Path.trans_mem hA (hlev hl')) hB)).trans ?_
  refine Path.HomotopicIn.trans ?_ ((Path.HomotopicIn.assoc hA (Path.trans_mem (hlev hl)
    (hlev hl')) hB).symm)
  refine Path.HomotopicIn.trans (Path.HomotopicIn.assoc hA (hlev hl)
    (Path.trans_mem hB (Path.trans_mem (Path.trans_mem hA (hlev hl')) hB))) ?_
  refine (Path.HomotopicIn.refl hA).hcomp ?_
  refine Path.HomotopicIn.trans ?_ (Path.HomotopicIn.assoc (hlev hl) (hlev hl') hB).symm
  refine (Path.HomotopicIn.refl (hlev hl)).hcomp ?_
  refine (Path.HomotopicIn.assoc hB (Path.trans_mem hA (hlev hl')) hB).symm.trans ?_
  refine Path.HomotopicIn.hcomp ?_ (Path.HomotopicIn.refl hB)
  refine (Path.HomotopicIn.assoc hB hA (hlev hl')).symm.trans ?_
  exact (hloop.hcomp (Path.HomotopicIn.refl (hlev hl'))).trans
    (Path.HomotopicIn.refl_trans (hlev hl'))

/-! ### Pairs of moving strands -/

variable {n : ℕ} {p : Fin n ↪ openDisc} {j k : Fin n}

/-- The points of the cylinder off a path and off the vertical lines over the points other than
the `j`-th and `k`-th. -/
def strandSpace (p : Fin n ↪ openDisc) (j k : Fin n) {a b : ℂ × ℝ} (N : Path a b) :
    Set (ℂ × ℝ) :=
  {x | x ∈ cylinder ∧ (∀ i, i ≠ j → i ≠ k → x.1 ≠ centres p i) ∧ x ∉ range N}

/-- Two paths that are the moving strands of a configuration. -/
structure IsPair (p : Fin n ↪ openDisc) (j k : Fin n)
    (q : Path ((centres p j, 0) : ℂ × ℝ) (centres p j, 1))
    (N : Path ((centres p k, 0) : ℂ × ℝ) (centres p k, 1)) : Prop where
  ne : j ≠ k
  left : ∀ t, q t ∈ strandSpace p j k N
  right : ∀ t, N t ∈ cylinder ∧ ∀ i, i ≠ j → i ≠ k → (N t).1 ≠ centres p i
  left_height : ∀ t, t ≠ 0 → t ≠ 1 → (q t).2 ∈ Ioo (0 : ℝ) 1
  right_height : ∀ t, t ≠ 0 → t ≠ 1 → (N t).2 ∈ Ioo (0 : ℝ) 1

variable {q : Path ((centres p j, 0) : ℂ × ℝ) (centres p j, 1)}
  {N : Path ((centres p k, 0) : ℂ × ℝ) (centres p k, 1)}

/-- The configuration of a pair: the other strands are vertical. -/
def IsPair.config (h : IsPair p j k q N) : Config (centres p) where
  path := Function.update (Function.update (straightConfig p).path k N) j q
  mem i t := by
    rcases eq_or_ne i j with rfl | hij
    · rw [update_self]; exact (h.left t).1
    rw [update_of_ne hij]
    rcases eq_or_ne i k with rfl | hik
    · rw [update_self]; exact (h.right t).1
    · rw [update_of_ne hik]; exact (straightConfig p).mem i t
  height_mem i t h0 h1 := by
    rcases eq_or_ne i j with rfl | hij
    · rw [update_self]; exact h.left_height t h0 h1
    rw [update_of_ne hij]
    rcases eq_or_ne i k with rfl | hik
    · rw [update_self]; exact h.right_height t h0 h1
    · rw [update_of_ne hik]; exact (straightConfig p).height_mem i t h0 h1
  path_ne := by
    have key : ∀ i l, i ≠ l → l ≠ j → ∀ s t,
        Function.update (Function.update (straightConfig p).path k N) j q i s ≠
          Function.update (Function.update (straightConfig p).path k N) j q l t := by
      intro i l hil hlj s t
      rw [update_of_ne hlj]
      rcases eq_or_ne i j with rfl | hij
      · rw [update_self]
        rcases eq_or_ne l k with rfl | hlk
        · rw [update_self]
          exact fun e => (h.left s).2.2 ⟨t, e.symm⟩
        · rw [update_of_ne hlk]
          exact fun e => (h.left s).2.1 l hlj hlk (congrArg Prod.fst e)
      rw [update_of_ne hij]
      rcases eq_or_ne i k with rfl | hik
      · rw [update_self, update_of_ne hil.symm]
        exact fun e => (h.right s).2 l hlj hil.symm (congrArg Prod.fst e)
      rw [update_of_ne hik]
      rcases eq_or_ne l k with rfl | hlk
      · rw [update_self]
        exact fun e => (h.right t).2 i hij hik (congrArg Prod.fst e).symm
      · rw [update_of_ne hlk]
        exact (straightConfig p).path_ne i l hil s t
    intro i l hil s t
    rcases eq_or_ne l j with rfl | hlj
    · exact (key l i hil.symm hil t s).symm
    · exact key i l hil hlj s t

/-- The class of a pair. -/
def IsPair.cls (h : IsPair p j k q N) : ConfigClass p :=
  ConfigClass.mk h.config

/-- The `j`-th strand of the configuration of a pair. -/
theorem IsPair.config_left (h : IsPair p j k q N) : h.config.path j = q :=
  update_self ..

/-- The `k`-th strand of the configuration of a pair. -/
theorem IsPair.config_right (h : IsPair p j k q N) : h.config.path k = N :=
  (update_of_ne h.ne.symm ..).trans (update_self ..)

/-- The vertical strands of the configuration of a pair. -/
theorem IsPair.config_other (h : IsPair p j k q N) {i : Fin n} (hj : i ≠ j) (hk : i ≠ k) (t : I) :
    h.config.path i t = (centres p i, (t : ℝ)) := by
  show Function.update (Function.update (straightConfig p).path k N) j q i t = _
  rw [update_of_ne hj, update_of_ne hk]
  rfl

/-- Moving the first path off the second does not change the class. -/
theorem IsPair.cls_congr_left {q' : Path ((centres p j, 0) : ℂ × ℝ) (centres p j, 1)}
    (h : IsPair p j k q N) (h' : IsPair p j k q' N)
    (hq : q.HomotopicIn (strandSpace p j k N) q') : h.cls = h'.cls := by
  refine ConfigClass.mk_eq_mk_iff.2 (Config.homotopic_update (i := j) ?_ fun i hi => ?_)
  · rw [h.config_left, h'.config_left]
    refine hq.mono fun x hx => ⟨hx.1, fun hmem => ?_⟩
    obtain ⟨i, hi, t, e⟩ := Config.mem_others.1 hmem
    rcases eq_or_ne i k with rfl | hik
    · rw [h.config_right] at e
      exact hx.2.2 ⟨t, e⟩
    · rw [h.config_other hi hik] at e
      exact hx.2.1 i hi hik (congrArg Prod.fst e).symm
  · rcases eq_or_ne i k with rfl | hik
    · rw [h.config_right, h'.config_right]
    · exact Path.ext (funext fun t => (h'.config_other hi hik t).trans (h.config_other hi hik t).symm)

/-- Moving the second path off the first does not change the class. -/
theorem IsPair.cls_congr_right {N' : Path ((centres p k, 0) : ℂ × ℝ) (centres p k, 1)}
    (h : IsPair p j k q N) (h' : IsPair p j k q N')
    (hN : N.HomotopicIn (strandSpace p k j q) N') : h.cls = h'.cls := by
  refine ConfigClass.mk_eq_mk_iff.2 (Config.homotopic_update (i := k) ?_ fun i hi => ?_)
  · rw [h.config_right, h'.config_right]
    refine hN.mono fun x hx => ⟨hx.1, fun hmem => ?_⟩
    obtain ⟨i, hi, t, e⟩ := Config.mem_others.1 hmem
    rcases eq_or_ne i j with rfl | hij
    · rw [h.config_left] at e
      exact hx.2.2 ⟨t, e⟩
    · rw [h.config_other hij hi] at e
      exact hx.2.1 i hi hij (congrArg Prod.fst e).symm
  · rcases eq_or_ne i j with rfl | hij
    · rw [h.config_left, h'.config_left]
    · exact Path.ext (funext fun t => (h'.config_other hij hi t).trans (h.config_other hij hi t).symm)

/-- A pair's class from a configuration with the same strands. -/
theorem IsPair.cls_eq (h : IsPair p j k q N) {c : Config (centres p)} (hq : c.path j = q)
    (hN : c.path k = N) (ho : ∀ i, i ≠ j → i ≠ k → ∀ t, c.path i t = (centres p i, (t : ℝ))) :
    h.cls = ConfigClass.mk c := by
  refine congrArg ConfigClass.mk (Config.ext fun i t => ?_)
  rcases eq_or_ne i j with rfl | hij
  · rw [h.config_left, hq]
  rcases eq_or_ne i k with rfl | hik
  · rw [h.config_right, hN]
  · rw [h.config_other hij hik, ho i hij hik]

end LinkHomotopy.Relation

end
