/-
The decaying forms on the product cylinder as sections over the cylinder.
-/
import Canon.Lemmas.GaugeAnalysis.WebProductCylinder.Variations

/-!
# Decaying forms on the product cylinder

The 1-forms of a pulled-back bundle that decay at both ends of the product cylinder are the smooth
decaying sections over the cylinder, and so are the pairs of a function and a self-dual 2-form that
decay there.

## Main definitions

* `GaugeAnalysis.WebProductCylinder.variations`, `GaugeAnalysis.WebProductCylinder.obstructions`: the
  decaying forms of a bundle.

## Main results

* `GaugeAnalysis.WebProductCylinder.timePath_mem`, `GaugeAnalysis.WebProductCylinder.ofPath_mem`: 1-forms.
* `GaugeAnalysis.WebProductCylinder.targetPath_mem`, `GaugeAnalysis.WebProductCylinder.ofTarget_mem`:
  functions and self-dual 2-forms.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb InstantonWeb.FlatModel InstantonWeb.CylinderModel

noncomputable section

namespace GaugeAnalysis.WebProductCylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S : Set M} {A : BifoldAtlas 3 I M S} {g : BifoldMetric A} {P : BifoldBundle A}

variable (g) in
/-- The 1-forms of a bundle over the product that decay at both ends. -/
def variations (Q : BifoldBundle (atlas A)) : Set (FrameOneForm (atlas A)) :=
  {u | Q.IsOneForm u ∧ IsExpSmall (Iic (-1)) ((productEnd g (some false)).oneFormPath u) ∧
    IsExpSmall (Ici 2) ((productEnd g (some true)).oneFormPath u)}

variable (g) in
/-- The functions with self-dual 2-forms of a bundle over the product that decay at both ends. -/
def obstructions (Q : BifoldBundle (atlas A)) :
    Set (FrameZeroForm (atlas A) × FrameTwoForm (atlas A)) :=
  {v | Q.IsZeroForm v.1 ∧ Q.IsTwoForm v.2 ∧
    (∀ q, ∀ z ∈ (atlas A).domain q, ∀ μ ν, selfDualPart (metric g) v.2 q z μ ν = v.2 q z μ ν) ∧
    IsExpSmall (Iic (-1)) ((productEnd g (some false)).formPath v) ∧
    IsExpSmall (Ici 2) ((productEnd g (some true)).formPath v)}

/-- On an end the path of a 1-form is its path over all times. -/
theorem oneFormPath_eq {u : FrameOneForm (atlas A)}
    (hu : (bundle P).IsOneForm u) (o : Option Bool) {t : ℝ} (ht : t ∈ window o) (i : A.Index)
    {x : Coord 3} (hx : x ∈ A.domain i) :
    ((productEnd g o).oneFormPath u t).1 i x = (timePath u t).1 i x ∧
      ∀ k, ((productEnd g o).oneFormPath u t).2 i x k = (timePath u t).2 i x k := by
  have h : u (o, i) (joinTime t x) = u (none, i) (joinTime t x) :=
    oneForm_window hu (q := (o, i)) ⟨ht, (spaceProj_joinTime t x).symm ▸ hx⟩
  exact ⟨congrFun h 0, fun k => congrFun h k.succ⟩

/-- On an end the spatial part of a 1-form is that over all times. -/
theorem slice_eq {u : FrameOneForm (atlas A)} (hu : (bundle P).IsOneForm u)
    (o : Option Bool) {t : ℝ} (ht : t ∈ window o) :
    (productEnd g o).slice u t = (timePath u t).2 := by
  funext i x k
  by_cases hx : x ∈ A.domain i
  · exact (oneFormPath_eq (g := g) hu o ht i hx).2 k
  · have h : ∀ o', u (o', i) (joinTime t x) = 0 := fun o' =>
      hu.2.1 _ _ fun hd => hx ((spaceProj_joinTime t x) ▸ hd.2)
    exact (congrFun (h o) k.succ).trans (congrFun (h none) k.succ).symm

/-- The path of a variation is a smooth decaying section over the cylinder. -/
theorem timePath_mem {u : FrameOneForm (atlas A)}
    (hu : u ∈ variations g (bundle P)) :
    timePath u ∈ cylinderSections P := by
  obtain ⟨h, hl, hr⟩ := hu
  obtain ⟨hf, hs⟩ := timePath_spec h
  refine ⟨hf, hs, isExpSmall_univ hs (a := -1) (b := 2) ?_ ?_⟩
  · exact isExpSmall_congr (isOpen_window (some false))
      (fun t (ht : t ≤ -1) => show t < 0 by linarith)
      (fun t ht i x hx => oneFormPath_eq (g := g) h (some false) ht i hx) hl
  · exact isExpSmall_congr (isOpen_window (some true))
      (fun t (ht : 2 ≤ t) => show 1 < t by linarith)
      (fun t ht i x hx => oneFormPath_eq (g := g) h (some true) ht i hx) hr

/-- The 1-form of a smooth decaying section over the cylinder is a variation. -/
theorem ofPath_mem {y : ℝ → FramePair A} (hy : y ∈ cylinderSections P) :
    ofPath y ∈ variations g (bundle P) := by
  obtain ⟨hf, hs, he⟩ := hy
  have h := isOneForm_ofPath hf hs
  have hback : ∀ (o : Option Bool) (T : Set ℝ), T ⊆ window o →
      IsExpSmall T ((productEnd g o).oneFormPath (ofPath y)) := fun o T hT => by
    refine isExpSmall_congr (isOpen_window o) hT (fun t ht i x hx => ?_)
      (isExpSmall_mono (subset_univ T) he)
    obtain ⟨e1, e2⟩ := oneFormPath_eq (g := g) h o ht i hx
    rw [timePath_ofPath] at e1 e2
    exact ⟨e1.symm, fun k => (e2 k).symm⟩
  exact ⟨h, hback (some false) _ fun t (ht : t ≤ -1) => show t < 0 by linarith,
    hback (some true) _ fun t (ht : 2 ≤ t) => show 1 < t by linarith⟩

/-- The path of a section and a 2-form is smooth and consists of forms. -/
theorem targetPath_spec {v : FrameZeroForm (atlas A) × FrameTwoForm (atlas A)}
    (h1 : (bundle P).IsZeroForm v.1) (h2 : (bundle P).IsTwoForm v.2) :
    (∀ t, P.IsZeroForm (targetPath v t).1 ∧ P.IsOneForm (targetPath v t).2) ∧
      IsSmoothPath univ (targetPath v) := by
  have hj : ∀ t, ContDiff ℝ ∞ fun x : Coord 3 => joinTime t x := fun t =>
    contDiff_joinTime.comp (contDiff_const.prodMk contDiff_id)
  have hmaps : ∀ t i, MapsTo (fun x : Coord 3 => joinTime t x) (A.domain i)
      ((atlas A).domain (none, i)) := fun t i x hx => ⟨trivial, by simpa using hx⟩
  have hnot : ∀ t i, ∀ x ∉ A.domain i, joinTime t x ∉ (atlas A).domain (none, i) :=
    fun t i x hx h => hx (by simpa using h.2)
  have hskew : ∀ (r : ℝ) (a : End3), star a = -a → star (r • a) = -(r • a) := fun r a h => by
    rw [star_smul, star_trivial, h, smul_neg_end]
  refine ⟨fun t => ⟨⟨fun i => ((h1.1 (none, i)).comp (hj t).contDiffOn (hmaps t i)).const_smul
      (-1 : ℝ), fun i x hx => ?_, fun i x => hskew _ _ (h1.2.2.1 _ _),
      fun i j V φ hl x hx hf => ?_⟩,
      fun i μ => ((h2.1 (none, i) 0 μ.succ).comp (hj t).contDiffOn (hmaps t i)).const_smul (2 : ℝ),
      fun i x hx => funext fun μ => ?_, fun i x μ => hskew _ _ (h2.2.2.1 _ _ _ _),
      fun i j V φ hl x hx hf μ => ?_⟩,
    fun i => ⟨(contDiffOn_joined (h1.1 _)).const_smul (-1 : ℝ),
      fun μ => (contDiffOn_joined (h2.1 _ 0 μ.succ)).const_smul (2 : ℝ)⟩⟩
  · change (-1 : ℝ) • v.1 (none, i) (joinTime t x) = 0
    rw [h1.2.1 _ _ (hnot t i x hx), smul_zero_end]
  · change ((-1 : ℝ) • v.1 (none, j) (joinTime t (φ x))) * P.transition i j x (φ x) =
      P.transition i j x (φ x) * ((-1 : ℝ) • v.1 (none, i) (joinTime t x))
    have h := h1.2.2.2 _ _ _ _ (isLift_joinTime hl) (joinTime t x) (by simpa using hx)
      (isFree_map.2 (by simpa using hf))
    rw [GaugeAnalysis.smul_mul_end3, mul_smul_end3]
    exact congrArg ((-1 : ℝ) • ·) (by simpa [bundle] using h)
  · change (2 : ℝ) • v.2 (none, i) (joinTime t x) 0 μ.succ = 0
    rw [congrFun (congrFun (h2.2.1 _ _ (hnot t i x hx)) 0) μ.succ]
    exact smul_zero_end _
  · have hd : DifferentiableAt ℝ φ x :=
      (hl.2.2.2.1.contDiffAt (hl.1.mem_nhds hx)).differentiableAt (by simp)
    have h := h2.2.2.2.2 _ _ _ _ (isLift_joinTime hl) (joinTime t x) (by simpa using hx)
      (isFree_map.2 (by simpa using hf)) 0 μ.succ
    rw [jacobian_joinTime (by simpa using hd)] at h
    simp [Fin.sum_univ_succ (n := 3), blockOne, bundle, zero_smul_end] at h
    change (∑ ν, jacobian φ x ν μ • ((2 : ℝ) • v.2 (none, j) (joinTime t (φ x)) 0 ν.succ)) *
        P.transition i j x (φ x) =
      P.transition i j x (φ x) * ((2 : ℝ) • v.2 (none, i) (joinTime t x) 0 μ.succ)
    rw [mul_smul_end3, ← h, ← GaugeAnalysis.smul_mul_end3]
    congr 1
    simp only [Fin.sum_univ_three]
    module

/-- On an end the path of a function and a 2-form is, up to the factors, that over all times. -/
theorem formPath_eq {v : FrameZeroForm (atlas A) × FrameTwoForm (atlas A)}
    (h1 : (bundle P).IsZeroForm v.1) (h2 : (bundle P).IsTwoForm v.2) (o : Option Bool) {t : ℝ}
    (ht : t ∈ window o) (i : A.Index) {x : Coord 3} (hx : x ∈ A.domain i) :
    ((productEnd g o).formPath v t).1 i x = (-1 : ℝ) • (targetPath v t).1 i x ∧
      ∀ k, ((productEnd g o).formPath v t).2 i x k = (2⁻¹ : ℝ) • (targetPath v t).2 i x k := by
  have hz : joinTime t x ∈ (atlas A).domain (o, i) := ⟨ht, (spaceProj_joinTime t x).symm ▸ hx⟩
  refine ⟨?_, fun k => ?_⟩
  · change v.1 (o, i) (joinTime t x) = (-1 : ℝ) • ((-1 : ℝ) • v.1 (none, i) (joinTime t x))
    rw [zeroForm_window h1 hz]
    module
  · change v.2 (o, i) (joinTime t x) 0 k.succ =
      (2⁻¹ : ℝ) • ((2 : ℝ) • v.2 (none, i) (joinTime t x) 0 k.succ)
    rw [twoForm_window h2 hz]
    module

/-- The path of an obstruction is a smooth decaying section over the cylinder. -/
theorem targetPath_mem {v : FrameZeroForm (atlas A) × FrameTwoForm (atlas A)}
    (hv : v ∈ obstructions g (bundle P)) :
    targetPath v ∈ cylinderSections P := by
  obtain ⟨h1, h2, -, hl, hr⟩ := hv
  obtain ⟨hf, hs⟩ := targetPath_spec h1 h2
  have hsmooth : ∀ o, IsSmoothPath (window o) ((productEnd g o).formPath v) := fun o i => by
    have hm : MapsTo (fun p : ℝ × Coord 3 => joinTime p.1 p.2) (window o ×ˢ A.domain i)
        ((atlas A).domain (o, i)) := fun p hp =>
      ⟨hp.1, (spaceProj_joinTime p.1 p.2).symm ▸ hp.2⟩
    exact ⟨(h1.1 (o, i)).comp contDiff_joinTime.contDiffOn hm,
      fun μ => (h2.1 (o, i) 0 μ.succ).comp contDiff_joinTime.contDiffOn hm⟩
  have hend : ∀ o (T : Set ℝ), T ⊆ window o → IsExpSmall T ((productEnd g o).formPath v) →
      IsExpSmall T (targetPath v) := fun o T hT h => by
    refine isExpSmall_congr (isOpen_window o) hT (fun t ht i x hx => ?_)
      (isExpSmall_smul (isOpen_window o) hT (hsmooth o) h (-1) 2)
    obtain ⟨e1, e2⟩ := formPath_eq (g := g) h1 h2 o ht i hx
    refine ⟨?_, fun k => ?_⟩
    · change (-1 : ℝ) • ((productEnd g o).formPath v t).1 i x = _
      rw [e1]
      module
    · change (2 : ℝ) • ((productEnd g o).formPath v t).2 i x k = _
      rw [e2]
      module
  exact ⟨hf, hs, isExpSmall_univ hs
    (hend (some false) (Iic (-1)) (fun t (ht : t ≤ -1) => show t < 0 by linarith) hl)
    (hend (some true) (Ici 2) (fun t (ht : 2 ≤ t) => show 1 < t by linarith) hr)⟩

/-- The function and form of a smooth decaying section over the cylinder are an obstruction. -/
theorem ofTarget_mem (hA : A.IsOriented) {y : ℝ → FramePair A} (hy : y ∈ cylinderSections P) :
    ofTarget g y ∈ obstructions g (bundle P) := by
  obtain ⟨hf, hs, he⟩ := hy
  obtain ⟨h1, h2⟩ := isForms_ofTarget (g := g) hA hf hs
  have hback : ∀ o (T : Set ℝ), T ⊆ window o →
      IsExpSmall T ((productEnd g o).formPath (ofTarget g y)) := fun o T hT => by
    refine isExpSmall_congr (isOpen_window o) hT (fun t ht i x hx => ?_)
      (isExpSmall_mono (subset_univ T)
        (isExpSmall_smul isOpen_univ (subset_univ _) hs he (-1) 2⁻¹))
    obtain ⟨e1, e2⟩ := formPath_eq (g := g) h1 h2 o ht i hx
    rw [targetPath_ofTarget] at e1 e2
    exact ⟨e1.symm, fun k => (e2 k).symm⟩
  exact ⟨h1, h2, fun q z hz => (ofTarget_selfDual y hz).2,
    hback (some false) _ fun t (ht : t ≤ -1) => show t < 0 by linarith,
    hback (some true) _ fun t (ht : 2 ≤ t) => show 1 < t by linarith⟩

/-- An obstruction is that of its path. -/
theorem ofTarget_targetPath (hA : A.IsOriented)
    {v : FrameZeroForm (atlas A) × FrameTwoForm (atlas A)}
    (hv : v ∈ obstructions g (bundle P)) :
    ofTarget g (targetPath v) = v := by
  obtain ⟨h1, h2, hsd, -, -⟩ := hv
  obtain ⟨hf, hs⟩ := targetPath_spec h1 h2
  obtain ⟨k1, k2⟩ := isForms_ofTarget (g := g) hA hf hs
  refine Prod.ext (funext fun q => funext fun z => ?_)
    (funext fun q => funext fun z => funext fun μ => funext fun ν => ?_)
  · by_cases hz : z ∈ (atlas A).domain q
    · rw [(ofTarget_apply _ hz.1).1, zeroForm_window h1 hz]
      change (-1 : ℝ) • ((-1 : ℝ) • v.1 (none, q.2) (joinTime (z 0) (spaceProj z))) = _
      rw [joinTime_spaceProj]
      module
    · rw [k1.2.1 q z hz, h1.2.1 q z hz]
  · by_cases hz : z ∈ (atlas A).domain q
    · refine selfDual_ext (g := metric g) (i := q) (z := z) rfl (g.posDef_gram q.2 _ hz.2).1
        (ofTarget_selfDual _ hz).1 (h2.2.2.2.1 q z) (ofTarget_selfDual _ hz).2
        (hsd q z hz) (fun k => ?_) μ ν
      rw [congrFun (congrFun (ofTarget_apply _ hz.1).2 0) k.succ, Pi.smul_apply, Pi.smul_apply,
        (twoFromTime_spec _ _).1, twoForm_window h2 hz]
      change (2 : ℝ)⁻¹ • ((2 : ℝ) • v.2 (none, q.2) (joinTime (z 0) (spaceProj z)) 0 k.succ) = _
      rw [joinTime_spaceProj]
      module
    · rw [k2.2.1 q z hz, h2.2.1 q z hz]

end GaugeAnalysis.WebProductCylinder

end
