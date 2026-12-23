/-
Isotopies of links along paths in a parameter space, and functors on isotopies.
-/
import Canon.Knot.LinkIsotopy
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.CategoryTheory.EqToHom

/-!
# Isotopies along paths of parameters

A family of links over a normed space of parameters, smooth in the parameter and the point
together, gives for every two parameters an isotopy along the segment between them.  As segments
are homotopic to broken lines, these isotopies compose up to isotopy of isotopies, and a functor
on isotopies sees them as a groupoid of pairs of parameters.

## Main definitions and results

* `Knot.Link.IsLinkFamily`, `Knot.Link.Isotopy.along`;
* `Knot.Link.Isotopy.isIsotopic_along_trans`: the isotopies along segments compose;
* `Knot.Link.Isotopy.atRest`: the isotopy to a reparametrisation that does not move;
* `Knot.Link.IsotopyFunctor`: isotopy-invariant functorial values of isotopies.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Knot.Link

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {Q : P → Link I M n}

/-- The family of links `Q` is smooth in the parameter and the point together. -/
def IsLinkFamily (Q : P → Link I M n) : Prop :=
  ∀ i, ContMDiff ((𝓘(ℝ, P)).prod 𝓘(ℝ, ℝ)) I ∞ fun x : P × ℝ => Q x.1 i x.2

/-- A family pulled back along a smooth map of parameters is smooth. -/
theorem IsLinkFamily.comp {P' : Type*} [NormedAddCommGroup P'] [NormedSpace ℝ P']
    (hQ : IsLinkFamily Q) {φ : P' → P} (hφ : ContDiff ℝ ∞ φ) :
    IsLinkFamily fun p => Q (φ p) := fun i =>
  (hQ i).comp ((hφ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)

namespace Isotopy

variable {L L' : Link I M n}

/-- Isotopies with the same motion are equal. -/
theorem eq_of_toFun_eq {f g : Isotopy L L'} (h : f.toFun = g.toFun) : f = g := by
  cases f; cases g; cases h; rfl

/-- The isotopy that rests at `L` and so arrives at every link of which `L` is a
reparametrisation. -/
def atRest (h : L'.IsReparametrization L) : Isotopy L L' where
  toFun _ := L
  contMDiff' i := (L.contMDiff i).comp contMDiff_snd
  start' := ⟨1, one_pos, fun _ _ => rfl⟩
  finish' := ⟨1, one_pos, fun _ _ => rfl⟩
  isReparametrization' := h

@[simp] theorem atRest_apply (h : L'.IsReparametrization L) (t : ℝ) : (atRest h).toFun t = L :=
  rfl

variable {a b c : P} (hQ : IsLinkFamily Q)

/-- The isotopy along a path of parameters that rests at `a` until `1 / 6` and at `b` from
`5 / 6` on. -/
def alongPath (w : ℝ → P) (hw : ContDiff ℝ ∞ w) (ha : ∀ t ≤ 1 / 6, w t = a)
    (hb : ∀ t, 5 / 6 ≤ t → w t = b) : Isotopy (Q a) (Q b) where
  toFun t := Q (w t)
  contMDiff' i := (hQ.comp hw) i
  start' := ⟨1 / 6, by norm_num, fun t ht => by rw [ha t ht.le]⟩
  finish' := ⟨1 / 6, by norm_num, fun t ht => by rw [hb t (by linarith), hb 1 (by norm_num)]⟩
  isReparametrization' := by
    rw [hb 1 (by norm_num)]
    exact (refl _).isReparametrization'

include hQ in
/-- Isotopies that run along paths of parameters with the same ends are isotopic. -/
theorem isIsotopic_of_paths {f g : Isotopy L L'} {η : ℝ} (hη : 0 < η) {w w' : ℝ → P}
    (hw : ContDiff ℝ ∞ w)
    (hw' : ContDiff ℝ ∞ w') (ha : ∀ t ≤ η, w t = a) (ha' : ∀ t ≤ η, w' t = a)
    (hb : ∀ t, 1 - η ≤ t → w t = b) (hb' : ∀ t, 1 - η ≤ t → w' t = b)
    (hf : ∀ t, f.toFun t = Q (w t)) (hg : ∀ t, g.toFun t = Q (w' t)) : f.IsIsotopic g := by
  have hL : Q a = L := by
    obtain ⟨ε, hε, h⟩ := f.start'
    rw [← ha (-1) (by linarith), ← hf]
    exact h _ (by linarith)
  have hend : Q b = f.toFun 1 := by rw [hf, hb 1 (by linarith)]
  have hwa : ∀ u t : ℝ, t ≤ η → w t + u • (w' t - w t) = a := fun u t ht => by
    simp [ha t ht, ha' t ht]
  have hwb : ∀ u t : ℝ, 1 - η ≤ t → w t + u • (w' t - w t) = b := fun u t ht => by
    simp [hb t ht, hb' t ht]
  refine ⟨fun u => ⟨fun t => Q (w t + u • (w' t - w t)),
    fun i => (hQ.comp (hw.add (contDiff_const.smul (hw'.sub hw)))) i,
    ⟨η, hη, fun t ht => by rw [hwa u t ht.le, hL]⟩,
    ⟨η, hη, fun t ht => by rw [hwb u t (by linarith), hwb u 1 (by linarith)]⟩, by
      rw [hwb u 1 (by linarith), hend]
      exact f.isReparametrization'⟩,
    eq_of_toFun_eq ?_, eq_of_toFun_eq ?_, fun i => ?_⟩
  · funext t; simp [hf]
  · funext t; simp [hg]
  · have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => w p.2 + p.1 • (w' p.2 - w p.2) :=
      (hw.comp contDiff_snd).add
        (contDiff_fst.smul ((hw'.comp contDiff_snd).sub (hw.comp contDiff_snd)))
    exact (hQ i).comp ((h.contMDiff.comp
      (contMDiff_fst.prodMk_space (contMDiff_fst.comp contMDiff_snd))).prodMk
      (contMDiff_snd.comp contMDiff_snd))

/-- The profile of a segment: `0` until `1 / 3` and `1` from `2 / 3` on. -/
def profile (t : ℝ) : ℝ := Real.smoothTransition (3 * t - 1)

theorem contDiff_profile : ContDiff ℝ ∞ profile :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem profile_of_le {t : ℝ} (h : t ≤ 1 / 3) : profile t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem profile_of_ge {t : ℝ} (h : 2 / 3 ≤ t) : profile t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The isotopy along the segment from `a` to `b`. -/
def along (a b : P) : Isotopy (Q a) (Q b) :=
  alongPath hQ (fun t => a + profile t • (b - a))
    (contDiff_const.add (contDiff_profile.smul contDiff_const))
    (fun t ht => by simp [profile_of_le (by linarith : t ≤ 1 / 3)])
    (fun t ht => by simp [profile_of_ge (by linarith : 2 / 3 ≤ t)])

theorem along_apply (a b : P) (t : ℝ) :
    (along hQ a b).toFun t = Q (a + profile t • (b - a)) := rfl

/-- The segment from a parameter to itself gives the isotopy at rest. -/
theorem along_self (a : P) : along hQ a a = refl (Q a) :=
  eq_of_toFun_eq (funext fun t => by rw [along_apply]; simp [refl])

theorem profile_mem_Icc (t : ℝ) : profile t ∈ Set.Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The path `w₁`, and then the path `w₂` moved to start where `w₁` ends. -/
def twoPath (w₁ w₂ : ℝ → P) (t : ℝ) : P :=
  w₁ (profile (2 * t)) + (w₂ (profile (2 * t - 1)) - w₂ 0)

section TwoPath

variable {w₁ w₂ : ℝ → P}

theorem contDiff_twoPath (h₁ : ContDiff ℝ ∞ w₁) (h₂ : ContDiff ℝ ∞ w₂) :
    ContDiff ℝ ∞ (twoPath w₁ w₂) :=
  (h₁.comp (contDiff_profile.comp (contDiff_const.mul contDiff_id))).add
    ((h₂.comp (contDiff_profile.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))).sub
      contDiff_const)

omit [NormedSpace ℝ P] in
theorem twoPath_of_le {t : ℝ} (ht : t ≤ 1 / 2) :
    twoPath w₁ w₂ t = w₁ (profile (2 * t)) := by
  simp [twoPath, profile_of_le (by linarith : 2 * t - 1 ≤ 1 / 3)]

omit [NormedSpace ℝ P] in
theorem twoPath_of_ge (h : w₁ 1 = w₂ 0) {t : ℝ} (ht : 1 / 2 ≤ t) :
    twoPath w₁ w₂ t = w₂ (profile (2 * t - 1)) := by
  simp [twoPath, profile_of_ge (by linarith : 2 / 3 ≤ 2 * t), h]

omit [NormedSpace ℝ P] in
theorem twoPath_start {t : ℝ} (ht : t ≤ 1 / 6) : twoPath w₁ w₂ t = w₁ 0 := by
  rw [twoPath_of_le (by linarith), profile_of_le (by linarith)]

omit [NormedSpace ℝ P] in
theorem twoPath_finish (h : w₁ 1 = w₂ 0) {t : ℝ} (ht : 5 / 6 ≤ t) : twoPath w₁ w₂ t = w₂ 1 := by
  rw [twoPath_of_ge h (by linarith), profile_of_ge (by linarith)]

end TwoPath

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- A composite runs along the family that its two isotopies run along. -/
theorem trans_toFun_eq {L'' : Link I M n} {f : Isotopy L L'} {g : Isotopy L' L''}
    (hend : f.toFun 1 = L') {W : ℝ → P} (h₁ : ∀ t ≤ 1 / 2, f.toFun (2 * t) = Q (W t))
    (h₂ : ∀ t, 1 / 2 < t → g.toFun (2 * t - 1) = Q (W t)) (t : ℝ) :
    (f.trans g).toFun t = Q (W t) := by
  by_cases ht : t ≤ 1 / 2
  · rw [trans_apply_of_le _ _ ht, h₁ t ht]
  · refine Link.ext fun i s => ?_
    rw [trans_apply_of_gt _ _ (not_le.1 ht) i s (j := i) (u := s) (by rw [hend]),
      h₂ t (not_le.1 ht)]

/-- The segments from `a` to `b` and on to `c` compose, up to isotopy of isotopies, to the
segment from `a` to `c`. -/
theorem isIsotopic_along_trans (a b c : P) :
    ((along hQ a b).trans (along hQ b c)).IsIsotopic (along hQ a c) := by
  let u : ℝ → P := fun s => a + s • (b - a)
  let v : ℝ → P := fun s => b + s • (c - b)
  have hu : ContDiff ℝ ∞ u := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hv : ContDiff ℝ ∞ v := contDiff_const.add (contDiff_id.smul contDiff_const)
  have huv : u 1 = v 0 := by simp [u, v]
  have h₀ : ∀ t ≤ 1 / 6, twoPath u v t = a := fun t ht => by simp [twoPath_start ht, u]
  have h₁ : ∀ t, 5 / 6 ≤ t → twoPath u v t = c := fun t ht => by
    simp [twoPath_finish huv ht, v]
  refine isIsotopic_of_paths hQ (η := 1 / 6) (by norm_num) (w' := fun t => a + profile t • (c - a))
    (contDiff_twoPath hu hv) (contDiff_const.add (contDiff_profile.smul contDiff_const))
    h₀ (fun t ht => by simp [profile_of_le (by linarith : t ≤ 1 / 3)])
    (fun t ht => h₁ t (by linarith))
    (fun t ht => by simp [profile_of_ge (by linarith : 2 / 3 ≤ t)])
    (trans_toFun_eq ?_ (fun t ht => by rw [twoPath_of_le ht]; rfl)
      (fun t ht => by rw [twoPath_of_ge huv ht.le]; rfl)) fun t => rfl
  rw [along_apply, profile_of_ge (by norm_num)]
  simp

/-- The isotopy along the segment from `a` to `b`, read between names of its ends. -/
def alongTo {L L' : Link I M n} (ha : Q a = L) (hb : Q b = L') : Isotopy L L' where
  toFun := (along hQ a b).toFun
  contMDiff' := (along hQ a b).contMDiff'
  start' := ha ▸ (along hQ a b).start'
  finish' := (along hQ a b).finish'
  isReparametrization' := hb ▸ (along hQ a b).isReparametrization'

theorem alongTo_apply {L L' : Link I M n} (ha : Q a = L) (hb : Q b = L') (t : ℝ) :
    (alongTo hQ ha hb).toFun t = Q (a + profile t • (b - a)) := rfl

theorem alongTo_apply_one {L L' : Link I M n} (ha : Q a = L) (hb : Q b = L') :
    (alongTo hQ ha hb).toFun 1 = L' := by
  rw [alongTo_apply, profile_of_ge (by norm_num), one_smul, add_sub_cancel, hb]

/-- Two rests in a row rest. -/
theorem atRest_trans {L L' L'' : Link I M n} (h : L'.IsReparametrization L)
    (h' : L''.IsReparametrization L') (h'' : L''.IsReparametrization L) :
    (atRest h).trans (atRest h') = atRest h'' := by
  refine eq_of_toFun_eq (funext fun t => ?_)
  by_cases ht : t ≤ 1 / 2
  · rw [trans_apply_of_le _ _ ht]
    rfl
  · obtain ⟨σ, θ, hσ⟩ := h
    exact Link.ext fun i s =>
      (trans_apply_of_gt _ _ (not_le.1 ht) i s ((hσ i).2.2.2 s)).trans ((hσ i).2.2.2 s).symm

end Isotopy

open CategoryTheory

/-- Values of isotopies in a category that do not see isotopies of isotopies and respect rest
and composition. -/
structure IsotopyFunctor (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] (n : ℕ) (C : Type*) [Category C] where
  /-- The value of a link. -/
  obj : Link I M n → C
  /-- The value of an isotopy. -/
  map : ∀ {L L' : Link I M n}, Isotopy L L' → (obj L ⟶ obj L')
  /-- Isotopic isotopies have one value. -/
  map_eq : ∀ {L L' : Link I M n} {f g : Isotopy L L'}, f.IsIsotopic g → map f = map g
  /-- Rest has the identity as value. -/
  map_refl : ∀ L, map (Isotopy.refl L) = 𝟙 (obj L)
  /-- A composite has the composite value. -/
  map_trans : ∀ {L L' L'' : Link I M n} (f : Isotopy L L') (g : Isotopy L' L''),
    map (f.trans g) = map f ≫ map g

namespace IsotopyFunctor

variable {C : Type*} [Category C] (Φ : IsotopyFunctor I M n C) (hQ : IsLinkFamily Q)

/-- The value of the segment from `a` to `b` of a family. -/
def segment (a b : P) : Φ.obj (Q a) ⟶ Φ.obj (Q b) := Φ.map (Isotopy.along hQ a b)

/-- The values of segments compose. -/
theorem segment_comp (a b c : P) :
    Φ.segment hQ a b ≫ Φ.segment hQ b c = Φ.segment hQ a c :=
  (Φ.map_trans _ _).symm.trans (Φ.map_eq (Isotopy.isIsotopic_along_trans hQ a b c))

/-- The segment from a parameter to itself has the identity as value. -/
theorem segment_self (a : P) : Φ.segment hQ a a = 𝟙 _ :=
  (congrArg Φ.map (Isotopy.along_self hQ a)).trans (Φ.map_refl _)

/-- The values of segments are isomorphisms. -/
def segmentIso (a b : P) : Φ.obj (Q a) ≅ Φ.obj (Q b) where
  hom := Φ.segment hQ a b
  inv := Φ.segment hQ b a
  hom_inv_id := (Φ.segment_comp hQ a b a).trans (Φ.segment_self hQ a)
  inv_hom_id := (Φ.segment_comp hQ b a b).trans (Φ.segment_self hQ b)

/-- Isotopies with one motion have one value, read between equal links. -/
theorem eqToHom_map_of_toFun_eq {L₁ L₁' L₂ L₂' : Link I M n} (f : Isotopy L₁ L₁')
    (g : Isotopy L₂ L₂') (h₀ : L₁ = L₂) (h₁ : L₁' = L₂') (h : f.toFun = g.toFun) :
    eqToHom (congrArg Φ.obj h₀.symm) ≫ Φ.map f ≫ eqToHom (congrArg Φ.obj h₁) = Φ.map g := by
  subst h₀ h₁
  simp [Isotopy.eq_of_toFun_eq h]

variable {a b c : P} {L L' L'' : Link I M n}

/-- The value of the segment from `a` to `b`, read between names of the links at the ends. -/
def segTo (a b : P) (ha : Q a = L) (hb : Q b = L') : Φ.obj L ⟶ Φ.obj L' :=
  eqToHom (congrArg Φ.obj ha.symm) ≫ Φ.segment hQ a b ≫ eqToHom (congrArg Φ.obj hb)

/-- The values of segments read between names compose. -/
theorem segTo_comp (ha : Q a = L) (hb : Q b = L') (hc : Q c = L'') :
    Φ.segTo hQ a b ha hb ≫ Φ.segTo hQ b c hb hc = Φ.segTo hQ a c ha hc := by
  subst ha hb hc
  simp [segTo, Φ.segment_comp]

/-- A segment from a parameter to itself, read at one link, has the identity as value. -/
theorem segTo_self (ha : Q a = L) : Φ.segTo hQ a a ha ha = 𝟙 _ := by
  subst ha
  simp [segTo, Φ.segment_self]

/-- Segments with the same links along them have one value. -/
theorem segTo_congr_Icc {P' : Type*} [NormedAddCommGroup P'] [NormedSpace ℝ P']
    {Q' : P' → Link I M n} (hQ' : IsLinkFamily Q') {a' b' : P'}
    (h : ∀ s ∈ Set.Icc (0 : ℝ) 1, Q (a + s • (b - a)) = Q' (a' + s • (b' - a')))
    (ha : Q a = L) (hb : Q b = L') (ha' : Q' a' = L) (hb' : Q' b' = L') :
    Φ.segTo hQ a b ha hb = Φ.segTo hQ' a' b' ha' hb' := by
  subst ha hb
  simp only [segTo, segment, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact (Φ.eqToHom_map_of_toFun_eq (Isotopy.along hQ' a' b') (Isotopy.along hQ a b) ha' hb'
    (funext fun t => (h _ (Isotopy.profile_mem_Icc t)).symm)).symm

/-- Segments with the same links on their whole lines have one value. -/
theorem segTo_congr {P' : Type*} [NormedAddCommGroup P'] [NormedSpace ℝ P']
    {Q' : P' → Link I M n} (hQ' : IsLinkFamily Q') {a' b' : P'}
    (h : ∀ s : ℝ, Q (a + s • (b - a)) = Q' (a' + s • (b' - a')))
    (ha : Q a = L) (hb : Q b = L') (ha' : Q' a' = L) (hb' : Q' b' = L') :
    Φ.segTo hQ a b ha hb = Φ.segTo hQ' a' b' ha' hb' :=
  Φ.segTo_congr_Icc hQ hQ' (fun s _ => h s) ha hb ha' hb'

/-- Two opposite sides of a square whose other sides rest have one value. -/
theorem segTo_square {Q : ℝ × ℝ → Link I M n} (hQ : IsLinkFamily Q) (h₀ : ∀ s, Q (s, 0) = L)
    (h₁ : ∀ s, Q (s, 1) = L') :
    Φ.segTo hQ (0, 0) (0, 1) (h₀ 0) (h₁ 0) = Φ.segTo hQ (1, 0) (1, 1) (h₀ 1) (h₁ 1) := by
  have hside : ∀ {N : Link I M n} (y : ℝ) (h : ∀ s, Q (s, y) = N),
      Φ.segTo hQ (0, y) (1, y) (h 0) (h 1) = 𝟙 _ := fun {N} y h =>
    (Φ.segTo_congr hQ hQ (fun s => by simpa using (h s).trans (h 0).symm)
      (h 0) (h 1) (h 0) (h 0)).trans (Φ.segTo_self hQ (h 0))
  have e := (Φ.segTo_comp hQ (h₀ 0) (h₁ 0) (h₁ 1) (b := ((0 : ℝ), (1 : ℝ)))).trans
    (Φ.segTo_comp hQ (h₀ 0) (h₀ 1) (h₁ 1) (b := ((1 : ℝ), (0 : ℝ)))).symm
  rw [hside 1 h₁, hside 0 h₀, Category.comp_id, Category.id_comp] at e
  exact e

/-- A segment read between names is the value of the isotopy along it. -/
theorem segTo_eq_map (ha : Q a = L) (hb : Q b = L') :
    Φ.segTo hQ a b ha hb = Φ.map (Isotopy.alongTo hQ ha hb) := by
  subst ha hb
  simp only [segTo, segment, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact congrArg Φ.map (Isotopy.eq_of_toFun_eq rfl)

/-- A family that does not move has the identity as value. -/
theorem segTo_const (h : ∀ p, Q p = L) (a b : P) : Φ.segTo hQ a b (h a) (h b) = 𝟙 _ :=
  (Φ.segTo_congr hQ hQ (fun _ => (h _).trans (h _).symm) (h a) (h b) (h a) (h a)).trans
    (Φ.segTo_self hQ (h a))

/-- Rest at the link itself has the identity as value. -/
theorem map_atRest_self (h : L.IsReparametrization L) : Φ.map (Isotopy.atRest h) = 𝟙 _ :=
  (congrArg Φ.map (Isotopy.eq_of_toFun_eq rfl)).trans (Φ.map_refl L)

/-- Two rests in a row have the value of one. -/
theorem map_atRest_comp {N N' N'' : Link I M n} (h : N'.IsReparametrization N)
    (h' : N''.IsReparametrization N') (h'' : N''.IsReparametrization N) :
    Φ.map (Isotopy.atRest h) ≫ Φ.map (Isotopy.atRest h') = Φ.map (Isotopy.atRest h'') :=
  (Φ.map_trans _ _).symm.trans (congrArg Φ.map (Isotopy.atRest_trans h h' h''))

/-- Changes of parameters commute with motions that move the points alike. -/
theorem segTo_comp_map_atRest {Q' : P → Link I M n} (hQ' : IsLinkFamily Q')
    {N N' : Link I M n} (ha : Q a = L) (hb : Q b = L') (ha' : Q' a = N) (hb' : Q' b = N')
    (hL : N.IsReparametrization L) (hL' : N'.IsReparametrization L')
    (h : ∀ p i s j u, L i s = N j u → Q p i s = Q' p j u) :
    Φ.segTo hQ a b ha hb ≫ Φ.map (Isotopy.atRest hL') =
      Φ.map (Isotopy.atRest hL) ≫ Φ.segTo hQ' a b ha' hb' := by
  rw [segTo_eq_map, segTo_eq_map, ← Φ.map_trans, ← Φ.map_trans]
  refine Φ.map_eq (Isotopy.isIsotopic_of_paths hQ (a := a) (b := b) (η := 1 / 6)
    (by norm_num)
    (w := fun t => a + Isotopy.profile (2 * t) • (b - a))
    (w' := fun t => a + Isotopy.profile (2 * t - 1) • (b - a))
    (contDiff_const.add ((Isotopy.contDiff_profile.comp
      (contDiff_const.mul contDiff_id)).smul contDiff_const))
    (contDiff_const.add ((Isotopy.contDiff_profile.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)).smul contDiff_const))
    (fun t ht => by simp [Isotopy.profile_of_le (by linarith : 2 * t ≤ 1 / 3)])
    (fun t ht => by simp [Isotopy.profile_of_le (by linarith : 2 * t - 1 ≤ 1 / 3)])
    (fun t ht => by simp [Isotopy.profile_of_ge (by linarith : 2 / 3 ≤ 2 * t)])
    (fun t ht => by simp [Isotopy.profile_of_ge (by linarith : 2 / 3 ≤ 2 * t - 1)])
    (Isotopy.trans_toFun_eq (Isotopy.alongTo_apply_one hQ ha hb) (fun t _ => rfl) fun t ht => by
      simp [Isotopy.profile_of_ge (by linarith : 2 / 3 ≤ 2 * t), hb])
    fun t => ?_)
  by_cases ht : t ≤ 1 / 2
  · rw [Isotopy.trans_apply_of_le _ _ ht, Isotopy.atRest_apply,
      Isotopy.profile_of_le (by linarith : 2 * t - 1 ≤ 1 / 3)]
    simp [ha]
  · obtain ⟨σ, θ, hσ⟩ := hL
    refine Link.ext fun i s => ?_
    rw [Isotopy.trans_apply_of_gt _ _ (not_le.1 ht) i s ((hσ i).2.2.2 s), Isotopy.alongTo_apply]
    exact (h _ i s _ _ ((hσ i).2.2.2 s)).symm

/-- The value along a path of parameters is the value of the segment between its ends. -/
theorem segTo_comp_path {φ : ℝ → P} (hφ : ContDiff ℝ ∞ φ) (ha : Q (φ 0) = L)
    (hb : Q (φ 1) = L') :
    Φ.segTo (hQ.comp hφ) 0 1 ha hb = Φ.segTo hQ (φ 0) (φ 1) ha hb := by
  rw [segTo_eq_map, segTo_eq_map]
  exact Φ.map_eq (Isotopy.isIsotopic_of_paths hQ (a := φ 0) (b := φ 1) (η := 1 / 6)
    (by norm_num)
    (w := fun t => φ (Isotopy.profile t))
    (w' := fun t => φ 0 + Isotopy.profile t • (φ 1 - φ 0))
    (hφ.comp Isotopy.contDiff_profile)
    (contDiff_const.add (Isotopy.contDiff_profile.smul contDiff_const))
    (fun t ht => by simp [Isotopy.profile_of_le (by linarith : t ≤ 1 / 3)])
    (fun t ht => by simp [Isotopy.profile_of_le (by linarith : t ≤ 1 / 3)])
    (fun t ht => by simp [Isotopy.profile_of_ge (by linarith : 2 / 3 ≤ t)])
    (fun t ht => by simp [Isotopy.profile_of_ge (by linarith : 2 / 3 ≤ t)])
    (fun t => by simp [Isotopy.alongTo_apply]) fun t => rfl)

end IsotopyFunctor

end Knot.Link

end
