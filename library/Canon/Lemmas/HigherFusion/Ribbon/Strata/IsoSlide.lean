import Canon.Lemmas.HigherFusion.Ribbon.Strata.Conjugate
import Canon.Lemmas.HigherFusion.Ribbon.Strata.Vertices

/-!
# Isomorphisms of bundles over the simplex slide to identities

A slide `κ` moves the coordinates `u` of the cubes over the strata towards the vertices: what an
isomorphism of bundles over the simplex did at the point `u` it does after the slide at the point
`(1 - κ) u + κ`.  The first bundle of a chain of isomorphisms stays, and the others become its
conjugates along the slid isomorphisms.  After the slide `0` the chain is the same, and after the
slide `1` it consists of the identities of the first bundle, if the isomorphisms were the identity
over the vertices.

## Main definitions

* `HigherFusion.Region.BundleChain.slide`: the slide of a chain of isomorphisms.

## Main results

* `HigherFusion.Region.BundleChain.slide_of_eq_zero`,
  `HigherFusion.Region.BundleChain.slide_of_eq_one`: its ends.
-/

open Set
open scoped ContDiff

noncomputable section

namespace HigherFusion.Region

open ParameterSpace (cube line IsSmooth isSmooth_fst)

variable {P Q : ParameterSpace} {q n : ℕ}

namespace BundleChain

variable (c : BundleChain P q n) (κ : P.Point → ℝ)

/-- The resolutions after the slide `κ`. -/
def slideSet (a : Fin (q + 1)) (j : Fin (n + 1)) : Set (P.prod (cube j)).Space :=
  {x | (x.1, toVertex κ x.2) ∈ (c.bundle a).U j ∧
    (c.iso a 0 j (x.1, toVertex κ x.2), x.2) ∈ (c.bundle 0).U j}

/-- The isomorphisms after the slide `κ`. -/
def slideIso (a b : Fin (q + 1)) (j : Fin (n + 1)) : (P.prod (cube j)).Space → Fin 3 → ℝ :=
  (c.slideSet κ a j).indicator fun x => c.iso a b j (x.1, toVertex κ x.2)

/-- Their homotopies of frames. -/
def slideIsoFrame (a b : Fin (q + 1)) (j : Fin (n + 1)) : (P.prod (cube j)).Space → unitInterval →
    Matrix (Fin 3) (Fin 3) ℝ :=
  (c.slideSet κ a j).indicator fun x => c.isoFrame a b j (x.1, toVertex κ x.2)

variable {κ}

/-- The slid isomorphisms on the slid resolutions. -/
theorem slideIso_of_mem {a : Fin (q + 1)} (b : Fin (q + 1)) {j : Fin (n + 1)}
    {x : (P.prod (cube j)).Space} (hx : x ∈ c.slideSet κ a j) :
    c.slideIso κ a b j x = c.iso a b j (x.1, toVertex κ x.2) ∧
      c.slideIsoFrame κ a b j x = c.isoFrame a b j (x.1, toVertex κ x.2) :=
  ⟨indicator_of_mem hx fun x => c.iso a b j (x.1, toVertex κ x.2),
    indicator_of_mem hx fun x => c.isoFrame a b j (x.1, toVertex κ x.2)⟩

/-- The slid isomorphisms carry the slid resolutions to each other. -/
theorem mem_slideSet_iff (a b : Fin (q + 1)) {j : Fin (n + 1)} {x : (P.prod (cube j)).Space}
    (hx : (x.1, toVertex κ x.2) ∈ (c.bundle a).U j) :
    (c.iso a b j (x.1, toVertex κ x.2), x.2) ∈ c.slideSet κ b j ↔ x ∈ c.slideSet κ a j :=
  and_congr (iff_of_true (c.iso_mem a b hx) hx)
    (iff_of_eq (congrArg (fun z => (z, x.2) ∈ (c.bundle 0).U j) (c.trans a b 0 j _ hx).1))

/-- The slid resolutions lie over the closed cubes. -/
theorem subset_slideSet {a : Fin (q + 1)} {j : Fin (n + 1)} {x : (P.prod (cube j)).Space}
    (hx : x ∈ c.slideSet κ a j) :
    (x.1, x.2.1) ∈ ((c.bundle a).fibre j).space ∧ ∀ k, x.2.2 k ∈ Icc 0 1 :=
  ⟨((c.bundle a).subset j _ hx.1).1, ((c.bundle 0).subset j _ hx.2).2⟩

/-- The slide fixes the resolutions of the first bundle. -/
theorem slideSet_zero (h₀ : ∀ s, 0 ≤ κ s) (h₁ : ∀ s, κ s ≤ 1) (j : Fin (n + 1)) :
    c.slideSet κ 0 j = (c.bundle 0).U j := by
  refine Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  · exact (congrArg (fun z => (z, x.2) ∈ (c.bundle 0).U j) (c.refl 0 j _ hx.1).1).mp hx.2
  · have hx' := (c.bundle 0).toVertex_mem h₀ h₁ hx
    exact ⟨hx', (congrArg (fun z => (z, x.2) ∈ (c.bundle 0).U j) (c.refl 0 j _ hx').1).mpr hx⟩

/-- The slid isomorphisms are framed maps. -/
theorem isFramedMap_slideIso (hκ : IsSmooth (Q := line) κ) (a b : Fin (q + 1)) (j : Fin (n + 1)) :
    IsFramedMap (resolved ((c.bundle a).fibre j) (c.slideSet κ a j))
      (resolved ((c.bundle b).fibre j) (c.slideSet κ b j)) (c.slideSet κ a j) (c.slideIso κ a b j)
      (c.slideIsoFrame κ a b j) := by
  let R (a : Fin (q + 1)) : Region (P.prod (cube j)) :=
    (resolved ((c.bundle a).fibre j) ((c.bundle a).U j)).pull (toVertex κ)
  have hR (a : Fin (q + 1)) : {x | (x.1, toVertex κ x.2) ∈ (c.bundle a).U j} = (R a).space :=
    Set.ext fun x => ⟨fun hx => ⟨((c.bundle a).subset j _ hx).1, hx⟩, fun hx => hx.2⟩
  have hS (a : Fin (q + 1)) : resolved ((c.bundle a).fibre j) (c.slideSet κ a j) =
      ⟨c.slideSet κ a j, (R a).wall, (R a).box⟩ :=
    Region.ext (inter_eq_right.2 fun x hx => (c.subset_slideSet hx).1) rfl rfl
  have h : IsFramedMap (R a) (R b) _ _ _ :=
    Map.isFramedMap_pull ⟨_, _, _, c.isFramedMap a b j⟩ (isSmooth_toVertex hκ j)
  rw [hS, hS]
  exact IsFramedMap.restrict (T := c.slideSet κ b j) (hR a ▸ h) (fun x hx => (hR a).le hx.1)
    (fun x hx => (hR b).le hx.1) fun x hx => c.mem_slideSet_iff a b ((hR a).ge hx)

/-- The slid resolutions are open in the products of the fibres with the closed cubes. -/
theorem exists_isOpen_slideSet (hκ : IsSmooth (Q := line) κ) (h₀ : ∀ s, 0 ≤ κ s)
    (h₁ : ∀ s, κ s ≤ 1) (a : Fin (q + 1)) (j : Fin (n + 1)) : ∃ O, IsOpen O ∧ c.slideSet κ a j =
      O ∩ (resolved ((c.bundle a).fibre j) {x | ∀ k, x.2.2 k ∈ Icc 0 1}).space := by
  obtain ⟨O, hO, hU⟩ := (c.bundle a).exists_isOpen j
  obtain ⟨O', hO', hU'⟩ := (c.bundle 0).exists_isOpen j
  have hθ : Continuous fun x : (P.prod (cube j)).Space => (x.1, toVertex κ x.2) :=
    continuous_fst.prodMk ((isSmooth_toVertex hκ j).continuous.comp' continuous_snd)
  let f := Map.pull ⟨_, _, _, c.isFramedMap a 0 j⟩ _ (isSmooth_toVertex hκ j)
  have hf : ContinuousOn (fun x => (f.ψ x, x.2)) f.U :=
    f.continuousOn_ψ.prodMk continuous_snd.continuousOn
  obtain ⟨W, hW, h⟩ := continuousOn_iff'.1 hf O' hO'
  refine ⟨W ∩ (fun x => (x.1, toVertex κ x.2)) ⁻¹' O, hW.inter (hO.preimage hθ), ?_⟩
  refine Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  · exact ⟨⟨(h.le ⟨(hU'.le hx.2).1, hx.1⟩).1, (hU.le hx.1).1⟩, c.subset_slideSet hx⟩
  · have hx' : x ∈ f.U := hU.ge ⟨hx.1.2, hx.2.1, toVertex_mem h₀ h₁ hx.2.2⟩
    exact ⟨hx', hU'.ge ⟨(h.ge ⟨hx.1.1, hx'⟩).1,
      ((c.bundle 0).subset j _ (c.iso_mem a 0 hx')).1, hx.2.2⟩⟩

/-- The slid isomorphisms lead to the slid resolutions. -/
theorem slideIso_mem {a : Fin (q + 1)} (b : Fin (q + 1)) {j : Fin (n + 1)}
    {x : (P.prod (cube j)).Space} (hx : x ∈ c.slideSet κ a j) :
    (c.slideIso κ a b j x, x.2) ∈ c.slideSet κ b j := by
  rw [(c.slideIso_of_mem b hx).1]
  exact (c.mem_slideSet_iff a b hx.1).2 hx

/-- The slid isomorphism of a bundle with itself is the identity. -/
theorem slideIso_refl {a : Fin (q + 1)} {j : Fin (n + 1)} {x : (P.prod (cube j)).Space}
    (hx : x ∈ c.slideSet κ a j) :
    c.slideIso κ a a j x = x.1 ∧ ∀ t, c.slideIsoFrame κ a a j x t = 1 := by
  rw [(c.slideIso_of_mem a hx).1, (c.slideIso_of_mem a hx).2]
  exact c.refl a j _ hx.1

/-- The slid isomorphisms compose. -/
theorem slideIso_trans {a : Fin (q + 1)} (b d : Fin (q + 1)) {j : Fin (n + 1)}
    {x : (P.prod (cube j)).Space} (hx : x ∈ c.slideSet κ a j) :
    c.slideIso κ b d j (c.slideIso κ a b j x, x.2) = c.slideIso κ a d j x ∧
      ∀ t, c.slideIsoFrame κ b d j (c.slideIso κ a b j x, x.2) t * c.slideIsoFrame κ a b j x t =
        c.slideIsoFrame κ a d j x t := by
  have h := c.slideIso_of_mem d (c.slideIso_mem b hx)
  rw [h.1, h.2, (c.slideIso_of_mem b hx).1, (c.slideIso_of_mem b hx).2,
    (c.slideIso_of_mem d hx).1, (c.slideIso_of_mem d hx).2]
  exact c.trans a b d j _ hx.1

/-- The slid isomorphisms carry the first bundle to the others. -/
def slideConjugation (hκ : IsSmooth (Q := line) κ) (h₀ : ∀ s, 0 ≤ κ s) (h₁ : ∀ s, κ s ≤ 1)
    (a : Fin (q + 1)) : (c.bundle 0).Conjugation where
  fibre := (c.bundle a).fibre
  U := c.slideSet κ a
  map := c.slideIso κ 0 a
  mapFrame := c.slideIsoFrame κ 0 a
  inv := c.slideIso κ a 0
  invFrame := c.slideIsoFrame κ a 0
  exists_isOpen := c.exists_isOpen_slideSet hκ h₀ h₁ a
  generic j x hx hu := by
    have h := (c.bundle a).generic j (x.1, toVertex κ x.2) hx (toVertex_pos h₀ h₁
      (fun k => Ioc_subset_Icc_self (hu k)) fun _ k => (hu k).1)
    exact ⟨h, (c.bundle 0).generic j _ ((c.bundle 0).subset j _ (c.iso_mem a 0 h)).1 hu⟩
  isFramedMap_map j := by
    have h := c.isFramedMap_slideIso hκ 0 a j
    rwa [c.slideSet_zero h₀ h₁] at h
  isFramedMap_inv j := by
    have h := c.isFramedMap_slideIso hκ a 0 j
    rwa [c.slideSet_zero h₀ h₁] at h
  inv_map j x hx := by
    rw [← c.slideSet_zero h₀ h₁] at hx
    have h := c.slideIso_trans a 0 hx
    have h' := c.slideIso_refl hx
    exact ⟨h.1.trans h'.1, fun t => (h.2 t).trans (h'.2 t)⟩
  map_inv j x hx := by
    have h := c.slideIso_trans 0 a hx
    have h' := c.slideIso_refl hx
    exact ⟨h.1.trans h'.1, fun t => (h.2 t).trans (h'.2 t)⟩

/-- **The slide of a chain of isomorphisms**: what an isomorphism did at the point `u` of a cube it
now does at the point `(1 - κ) u + κ`. -/
def slide (hκ : IsSmooth (Q := line) κ) (h₀ : ∀ s, 0 ≤ κ s) (h₁ : ∀ s, κ s ≤ 1) :
    BundleChain P q n where
  bundle a := (c.slideConjugation hκ h₀ h₁ a).bundle
  iso := c.slideIso κ
  isoFrame := c.slideIsoFrame κ
  isFramedMap := c.isFramedMap_slideIso hκ
  refl _ _ _ := c.slideIso_refl
  trans _ b d _ _ := c.slideIso_trans b d
  link a b i j h x hx hi := by
    have e := c.slideIso_trans b 0 hx
    have hy := c.slideIso_mem 0 hx
    rw [c.slideSet_zero h₀ h₁] at hy
    let z := toLower h x ((c.bundle 0).link i j h (c.slideIso κ a 0 j x, x.2))
    have hz : z ∈ c.slideSet κ 0 i :=
      (c.slideSet_zero h₀ h₁ i).ge ((c.bundle 0).toLower_mem h hy hi)
    have e' := c.slideIso_trans a b hz
    have ha : (c.slideConjugation hκ h₀ h₁ a).link i j h x = c.slideIso κ 0 a i z :=
      (c.slideConjugation hκ h₀ h₁ a).link_eq h hx hi
    have ha' : ∀ t, (c.slideConjugation hκ h₀ h₁ a).frame i j h x t =
        c.slideIsoFrame κ 0 a i z t * ((c.bundle 0).frame i j h (c.slideIso κ a 0 j x, x.2) t *
          c.slideIsoFrame κ a 0 j x t) :=
      (c.slideConjugation hκ h₀ h₁ a).frame_eq h hx hi
    have hb : (c.slideConjugation hκ h₀ h₁ b).link i j h (c.slideIso κ a b j x, x.2) =
        c.slideIso κ 0 b i z :=
      ((c.slideConjugation hκ h₀ h₁ b).link_eq h (c.slideIso_mem b hx) hi).trans (congrArg
        (fun y => c.slideIso κ 0 b i (toLower h x ((c.bundle 0).link i j h (y, x.2)))) e.1)
    have hb' : ∀ t, (c.slideConjugation hκ h₀ h₁ b).frame i j h (c.slideIso κ a b j x, x.2) t =
        c.slideIsoFrame κ 0 b i z t * ((c.bundle 0).frame i j h (c.slideIso κ a 0 j x, x.2) t *
          c.slideIsoFrame κ b 0 j (c.slideIso κ a b j x, x.2) t) := fun t =>
      ((c.slideConjugation hκ h₀ h₁ b).frame_eq h (c.slideIso_mem b hx) hi t).trans (congrArg
        (fun y => c.slideIsoFrame κ 0 b i (toLower h x ((c.bundle 0).link i j h (y, x.2))) t *
          ((c.bundle 0).frame i j h (y, x.2) t *
            c.slideIsoFrame κ b 0 j (c.slideIso κ a b j x, x.2) t)) e.1)
    have hz' : toLower h x ((c.slideConjugation hκ h₀ h₁ a).link i j h x) =
        (c.slideIso κ 0 a i z, z.2) := Prod.ext ha rfl
    refine ⟨hb.trans (e'.1.symm.trans (congrArg _ hz'.symm)), fun t => ?_⟩
    refine (congrArg₂ (· * ·) (hb' t) rfl).trans (Eq.trans ?_ (congrArg₂ (· * ·)
      (congrArg (fun y => c.slideIsoFrame κ a b i y t) hz'.symm) (ha' t).symm))
    rw [mul_assoc, mul_assoc, e.2, ← mul_assoc (c.slideIsoFrame κ a b i _ t), e'.2]

/-- Slides pull back along smooth maps of the parameters. -/
theorem slide_pull (c : BundleChain Q q n) {κ : Q.Point → ℝ} (hκ : IsSmooth (Q := line) κ)
    (h₀ : ∀ s, 0 ≤ κ s) (h₁ : ∀ s, κ s ≤ 1) {g : P.Point → Q.Point} (hg : IsSmooth g) :
    (c.slide hκ h₀ h₁).pull g hg =
      (c.pull g hg).slide (κ := fun s => κ (g s)) (hκ.comp hg) (fun _ => h₀ _) fun _ => h₁ _ :=
  rfl

/-- Equal slides. -/
theorem slide_congr {κ κ' : P.Point → ℝ} {hκ : IsSmooth (Q := line) κ} {h₀ : ∀ s, 0 ≤ κ s}
    {h₁ : ∀ s, κ s ≤ 1} {hκ' : IsSmooth (Q := line) κ'} {h₀' : ∀ s, 0 ≤ κ' s}
    {h₁' : ∀ s, κ' s ≤ 1} (h : κ = κ') : c.slide hκ h₀ h₁ = c.slide hκ' h₀' h₁' := by
  subst h
  rfl

/-- The link maps of a slide. -/
theorem slide_link_of_mem (hκ : IsSmooth (Q := line) κ) (h₀ : ∀ s, 0 ≤ κ s) (h₁ : ∀ s, κ s ≤ 1)
    {a : Fin (q + 1)} {i j : Fin (n + 1)} (h : i ≤ j) {x : (P.prod (cube j)).Space}
    (hx : x ∈ c.slideSet κ a j) (hi : x.2.2 ∈ face i j) :
    ((c.slide hκ h₀ h₁).bundle a).link i j h x = c.slideIso κ 0 a i
        (toLower h x ((c.bundle 0).link i j h (c.slideIso κ a 0 j x, x.2))) ∧
      ∀ t, ((c.slide hκ h₀ h₁).bundle a).frame i j h x t = c.slideIsoFrame κ 0 a i
        (toLower h x ((c.bundle 0).link i j h (c.slideIso κ a 0 j x, x.2))) t *
          ((c.bundle 0).frame i j h (c.slideIso κ a 0 j x, x.2) t * c.slideIsoFrame κ a 0 j x t) :=
  ⟨(c.slideConjugation hκ h₀ h₁ a).link_eq h hx hi,
    (c.slideConjugation hκ h₀ h₁ a).frame_eq h hx hi⟩

/-- The slide `0` changes nothing. -/
theorem slide_of_eq_zero (hκ : IsSmooth (Q := line) κ) (h₀ : ∀ s, 0 ≤ κ s) (h₁ : ∀ s, κ s ≤ 1)
    (h : ∀ s, κ s = 0) : c.slide hκ h₀ h₁ = c := by
  have e {j : ℕ} (s : (P.prod (cube j)).Point) : toVertex κ s = s :=
    Prod.ext rfl (funext fun k => by simp [toVertex, h])
  have hS (a : Fin (q + 1)) (j : Fin (n + 1)) : c.slideSet κ a j = (c.bundle a).U j := by
    refine Set.ext fun x => ?_
    simp only [slideSet, e]
    exact ⟨fun hx => hx.1, fun hx => ⟨hx, c.iso_mem a 0 hx⟩⟩
  have hiso {a : Fin (q + 1)} (b : Fin (q + 1)) {j : Fin (n + 1)} {x : (P.prod (cube j)).Space}
      (hx : x ∈ (c.bundle a).U j) : c.slideIso κ a b j x = c.iso a b j x ∧
        c.slideIsoFrame κ a b j x = c.isoFrame a b j x := by
    have := c.slideIso_of_mem b ((hS a j).ge hx)
    rwa [e] at this
  refine ext_of_mem (funext fun a => SimplexBundle.ext_of_mem rfl (funext (hS a))
    fun i j hij x hx hi => ?_) fun a b j x hx => hiso b ((hS a j).le hx)
  have hl := c.slide_link_of_mem hκ h₀ h₁ hij hx hi
  have hx' : x ∈ (c.bundle a).U j := (hS a j).le hx
  rw [(hiso 0 hx').1, (hiso 0 hx').2] at hl
  obtain ⟨e₁, e₂⟩ := c.link a 0 i j hij x hx' hi
  let w := toLower hij x ((c.bundle a).link i j hij x)
  have hw : w ∈ (c.bundle a).U i := (c.bundle a).toLower_mem hij hx' hi
  have e₃ := c.trans a 0 a i w hw
  have e₄ := c.refl a i w hw
  have e₅ := hiso a (c.iso_mem a 0 hw)
  rw [e₁] at hl
  refine ⟨hl.1.trans (e₅.1.trans (e₃.1.trans e₄.1)), funext fun t => (hl.2 t).trans ?_⟩
  rw [← e₁, e₂ t, e₁, ← mul_assoc]
  exact (congrArg (· * _) ((congrArg (· * _) (congrFun e₅.2 t)).trans
    ((e₃.2 t).trans (e₄.2 t)))).trans (one_mul _)

/-- The slide `1` of isomorphisms that are the identity over the vertices consists of identities of
the first bundle. -/
theorem slide_of_eq_one (hκ : IsSmooth (Q := line) κ) (h₀ : ∀ s, 0 ≤ κ s) (h₁ : ∀ s, κ s ≤ 1)
    (h : ∀ s, κ s = 1) (hc : c.IsRigid) :
    c.slide hκ h₀ h₁ = c.select fun _ : Fin (q + 1) => 0 := by
  have e {j : ℕ} (s : (P.prod (cube j)).Point) : toVertex κ s = (s.1, 1) :=
    Prod.ext rfl (funext fun k => (by simp [toVertex, h] : _ = (1 : ℝ)))
  have hD (a : Fin (q + 1)) (j : Fin (n + 1)) {x : (P.prod (cube j)).Space}
      (hx : x ∈ (c.bundle 0).U j) : (x.1, x.2.1) ∈ ((c.bundle a).fibre j).space :=
    (congrArg (fun D : Fin (n + 1) → Region P => (x.1, x.2.1) ∈ (D j).space) (hc.fibre 0 a)).mp
      ((c.bundle 0).subset j x hx).1
  have hiso (a b : Fin (q + 1)) {j : Fin (n + 1)} {x : (P.prod (cube j)).Space}
      (hx : (x.1, x.2.1) ∈ ((c.bundle a).fibre j).space) :
      c.iso a b j (x.1, toVertex κ x.2) = x.1 ∧
        ∀ t, c.isoFrame a b j (x.1, toVertex κ x.2) t = 1 := by
    rw [e]
    exact hc.iso a b j (x.1, x.2.1) hx
  have hS (a : Fin (q + 1)) (j : Fin (n + 1)) : c.slideSet κ a j = (c.bundle 0).U j := by
    refine Set.ext fun x => ⟨fun hx => ?_, fun hx => ⟨?_, ?_⟩⟩
    · exact (congrArg (fun y => (y, x.2) ∈ (c.bundle 0).U j)
        (hiso a 0 (c.subset_slideSet hx).1).1).mp hx.2
    · rw [e]
      exact (c.bundle a).generic j _ (hD a j (x := x) hx) fun _ => ⟨zero_lt_one, le_rfl⟩
    · exact (congrArg (fun y => (y, x.2) ∈ (c.bundle 0).U j) (hiso a 0 (hD a j hx)).1).mpr hx
  have hiso' (a b : Fin (q + 1)) {j : Fin (n + 1)} {x : (P.prod (cube j)).Space}
      (hx : x ∈ (c.bundle 0).U j) :
      c.slideIso κ a b j x = x.1 ∧ ∀ t, c.slideIsoFrame κ a b j x t = 1 := by
    have h' := c.slideIso_of_mem b ((hS a j).ge hx)
    rw [h'.1, h'.2]
    exact hiso a b (hD a j hx)
  refine ext_of_mem (funext fun a => SimplexBundle.ext_of_mem (hc.fibre a 0) (funext (hS a))
    fun i j hij x hx hi => ?_) fun a b j x hx => ?_
  · have hl := c.slide_link_of_mem hκ h₀ h₁ hij hx hi
    have hx' : x ∈ (c.bundle 0).U j := (hS a j).le hx
    have hy := (c.bundle 0).toLower_mem hij hx' hi
    rw [(hiso' a 0 hx').1] at hl
    refine ⟨hl.1.trans (hiso' 0 a hy).1, funext fun t => (hl.2 t).trans ?_⟩
    rw [(hiso' a 0 hx').2]
    exact (congrArg (· * _) ((hiso' 0 a hy).2 t)).trans ((one_mul _).trans (mul_one _))
  · have hx' : x ∈ (c.bundle 0).U j := (hS a j).le hx
    have h' := c.refl 0 j x hx'
    have h'' := hiso' a b hx'
    exact ⟨h''.1.trans h'.1.symm, funext fun t => (h''.2 t).trans (h'.2 t).symm⟩

/-- Slides of isomorphisms that are the identity over the vertices are so, too. -/
theorem IsRigid.slide {c : BundleChain P q n} (hc : c.IsRigid) (hκ : IsSmooth (Q := line) κ)
    (h₀ : ∀ s, 0 ≤ κ s) (h₁ : ∀ s, κ s ≤ 1) : (c.slide hκ h₀ h₁).IsRigid where
  fibre := hc.fibre
  iso a b j x hx := by
    have hx' : (x.1, x.2, (1 : Fin j → ℝ)) ∈ c.slideSet κ a j :=
      (c.slideConjugation hκ h₀ h₁ a).generic j _ hx fun _ => ⟨zero_lt_one, le_rfl⟩
    have e : toVertex κ ((x.2, 1) : (P.prod (cube j)).Point) = (x.2, 1) :=
      Prod.ext rfl (funext fun _ =>
        (congrArg (· + κ x.2) (mul_one (1 - κ x.2))).trans (sub_add_cancel 1 _))
    have h := c.slideIso_of_mem b hx'
    rw [e] at h
    have h' := hc.iso a b j x hx
    exact ⟨h.1.trans h'.1, fun t => (congrFun h.2 t).trans (h'.2 t)⟩

end BundleChain

end HigherFusion.Region

end
