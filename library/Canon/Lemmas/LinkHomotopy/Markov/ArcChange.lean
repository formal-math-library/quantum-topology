/-
Straight insertion along different arcs differs by a conjugation.
-/
import Canon.Lemmas.LinkHomotopy.ClassGroup
import Canon.Lemmas.LinkHomotopy.Markov.Merge
import Canon.Lemmas.LinkHomotopy.Markov.Route
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Changing the arc

A strand that runs out along an arc in the bottom face, up the wall of the cylinder and back in
the top face is off any strands in the open disc.  Off strands that avoid the wall over the arc it
is the vertical strand.  Conjugating by the loop made of two arcs and a piece of the circle turns
the detour along one arc into the detour along the other.

## Main definitions and results

* `LinkHomotopy.detour`, `LinkHomotopy.detourClass`.
* `LinkHomotopy.detourClass_congr`, `LinkHomotopy.detourClass_eq_vertical`.
* `LinkHomotopy.exists_detourClass_conj`: the change of the arc.
-/

open Set Function
open scoped unitInterval
open DiscStringLink (openDisc centres cylinder)

noncomputable section

namespace LinkHomotopy

variable {n : ℕ} {p : Fin (n + 1) ↪ openDisc} {i : Fin (n + 1)}
  {D : Config (centres (i.succAboveEmb.trans p))}

/-- A plane path at a constant height. -/
def atHeight {x y : ℂ} (ω : Path x y) (h : ℝ) : Path ((x, h) : ℂ × ℝ) (y, h) :=
  ω.map (continuous_id.prodMk continuous_const)

/-- The points of a path at a constant height. -/
theorem atHeight_apply {x y : ℂ} (ω : Path x y) (h : ℝ) (t : I) : atHeight ω h t = (ω t, h) :=
  rfl

/-- The strand out along a path below, up, and back above. -/
def detour {w : ℂ} (ω : Path (centres p i) w) :
    Path ((centres p i, 0) : ℂ × ℝ) (centres p i, 1) :=
  (atHeight ω 0).trans ((Path.segment ((w, 0) : ℂ × ℝ) (w, 1)).trans (atHeight ω.symm 1))

/-- A vertical segment lies over its point, between its ends. -/
theorem vertical_mem {z : ℂ} {a b : ℝ} (hab : a ≤ b) (t : I) :
    (Path.segment ((z, a) : ℂ × ℝ) (z, b) t).1 = z ∧
      (Path.segment ((z, a) : ℂ × ℝ) (z, b) t).2 ∈ Icc a b := by
  obtain ⟨h1, h2⟩ := Path.segment_mem_of_convex ((convex_singleton z).prod (convex_Icc a b))
    (show ((z, a) : ℂ × ℝ) ∈ ({z} : Set ℂ) ×ˢ Icc a b from ⟨rfl, le_rfl, hab⟩)
    (show ((z, b) : ℂ × ℝ) ∈ ({z} : Set ℂ) ×ˢ Icc a b from ⟨rfl, hab, le_rfl⟩) t
  exact ⟨h1, h2⟩

/-- A point of a face over none of the other points is off the other strands. -/
theorem face_mem_free {x : ℂ × ℝ} (hx : x.1 ∈ otherFree p i) (hh : x.2 = 0 ∨ x.2 = 1) :
    x ∈ D.free := by
  refine Config.mem_free_of_face ⟨hx.1, ?_⟩ hh fun j e =>
    hx.2 ⟨_, Fin.succAbove_ne i j, e.symm⟩
  rcases hh with h | h <;> rw [h] <;> norm_num

/-- The detour is off strands in the open disc. -/
theorem detour_mem {w : ℂ} (hw : ‖w‖ = 1) {ω : Path (centres p i) w}
    (hω : ∀ t, ω t ∈ otherFree p i) (hD : ∀ j t, ‖(D.path j t).1‖ < 1) (t : I) :
    detour ω t ∈ D.free := by
  refine Path.trans_mem (fun s => face_mem_free (hω s) (Or.inl rfl)) (Path.trans_mem (fun s => ?_)
    fun s => face_mem_free (x := (ω.symm s, 1)) (hω _) (Or.inr rfl)) t
  obtain ⟨h1, h2⟩ := vertical_mem (z := w) (zero_le_one (α := ℝ)) s
  refine Config.mem_free_of_norm hD ⟨mem_closedBall_zero_iff.2 ?_, h2⟩ ?_
  · rw [h1]; exact hw.le
  · rw [h1]; exact hw

/-- The class of a configuration with the detour strand. -/
def detourClass (D : Config (centres (i.succAboveEmb.trans p))) {w : ℂ}
    (ω : Path (centres p i) w) (h : ∀ t, detour ω t ∈ D.free) : ConfigClass p :=
  Config.insertClass (detour ω) D h

/-- The detour class depends on the other strands only up to link homotopy. -/
theorem detourClass_congr {D' : Config (centres (i.succAboveEmb.trans p))} (h : D.Homotopic D')
    {w : ℂ} (hw : ‖w‖ = 1) {ω : Path (centres p i) w} (hω : ∀ t, ω t ∈ otherFree p i)
    (hD : ∀ j t, ‖(D.path j t).1‖ < 1) (hD' : ∀ j t, ‖(D'.path j t).1‖ < 1) :
    detourClass D ω (detour_mem hw hω hD) = detourClass D' ω (detour_mem hw hω hD') := by
  obtain ⟨C, hC, rfl, rfl, hCn⟩ :=
    h.exists_family_norm_lt (s := univ) (fun j _ t => hD j t) fun j _ t => hD' j t
  exact Config.insertClass_family C (fun _ => detour ω) hC
    ((detour ω).continuous.comp continuous_snd)
    fun u => detour_mem hw hω fun j t => hCn u j trivial t

/-- Off strands that avoid the wall over the path, the detour is the vertical strand. -/
theorem detourClass_eq_vertical {w : ℂ} {ω : Path (centres p i) w}
    (hω : ∀ t, ω t ∈ otherFree p i) (hD : ∀ j t, (D.path j t).1 ∉ range ω)
    (h : ∀ t, detour ω t ∈ D.free) :
    ∃ hv, detourClass D ω h = Config.insertClass
      (Path.segment ((centres p i, 0) : ℂ × ℝ) (centres p i, 1)) D hv := by
  have hsub : range ω ×ˢ Icc (0 : ℝ) 1 ⊆ D.free := by
    rintro x ⟨⟨s, hs⟩, hx⟩
    exact Config.mem_free_of_notMem hD ⟨hs ▸ (hω s).1, hx⟩ ⟨s, hs⟩
  have hm : ∀ t, ω t ∈ range ω := mem_range_self
  have hms : ∀ t, ω.symm t ∈ range ω := fun t => mem_range_self _
  have hp : centres p i ∈ range ω := ⟨0, ω.source⟩
  have hw : w ∈ range ω := ⟨1, ω.target⟩
  have key : ∀ t, (detour ω t).1 = (ω.trans ((Path.refl w).trans ω.symm)) t ∧
      (detour ω t).2 ∈ Icc (0 : ℝ) 1 := fun t => by
    simp only [detour, Path.trans_apply]
    split_ifs
    · exact ⟨rfl, by simp [atHeight_apply]⟩
    · exact vertical_mem zero_le_one _
    · exact ⟨rfl, by simp [atHeight_apply]⟩
  have hh : (detour ω).HomotopicIn D.free
      (Path.segment ((centres p i, 0) : ℂ × ℝ) (centres p i, 1)) :=
    (homotopicIn_of_fst (convex_Icc 0 1) (fun t => (key t).2)
      (fun t => (vertical_mem (z := centres p i) zero_le_one t).2)
      (fun t => (key t).1)
      (π' := Path.refl _)
      (fun t => (vertical_mem (z := centres p i) zero_le_one t).1)
      (((Path.HomotopicIn.refl hm).hcomp (Path.HomotopicIn.refl_trans hms)).trans
        (Path.HomotopicIn.trans_symm hm))).mono hsub
  exact ⟨hh.mem_right, Config.insertClass_congr hh⟩

/-- Below and above the band, loops pass over the squeezed strands. -/
theorem outer_mem_free {x : ℂ × ℝ} (hx : x.1 ∈ otherFree p i) (hh : x.2 ∈ Icc (0 : ℝ) 1)
    (hb : x.2 ∉ Ioo (1 / 2 : ℝ) (3 / 4)) : x ∈ D.squeeze.free :=
  Config.mem_free_squeeze ⟨hx.1, hh⟩ hb fun j e => hx.2 ⟨_, Fin.succAbove_ne i j, e.symm⟩

/-- Paths below and above the band along a loop and its reverse go into the band. -/
theorem outer_homotopicIn {γ : Path (centres p i) (centres p i)}
    (hγ : ∀ t, γ t ∈ otherFree p i)
    {lo : Path ((centres p i, 0) : ℂ × ℝ) (centres p i, 1 / 2)}
    {hi : Path ((centres p i, 3 / 4) : ℂ × ℝ) (centres p i, 1)} {π π' : Path _ _}
    (hlo : ∀ t, (lo t).1 = π t ∧ (lo t).2 ∈ Icc (0 : ℝ) (1 / 2))
    (hhi : ∀ t, (hi t).1 = π' t ∧ (hi t).2 ∈ Icc (3 / 4 : ℝ) 1)
    (hπ : π.HomotopicIn (otherFree p i) γ) (hπ' : π'.HomotopicIn (otherFree p i) γ.symm)
    {M : Path ((centres p i, 1 / 2) : ℂ × ℝ) (centres p i, 3 / 4)}
    (hM : ∀ t, M t ∈ D.squeeze.free) :
    (lo.trans (M.trans hi)).HomotopicIn D.squeeze.free
      ((Path.segment ((centres p i, 0) : ℂ × ℝ) (centres p i, 1 / 2)).trans
        (((atHeight γ (1 / 2)).trans (M.trans (atHeight γ.symm (3 / 4)))).trans
          (Path.segment ((centres p i, 3 / 4) : ℂ × ℝ) (centres p i, 1)))) := by
  have hP : centres p i ∈ otherFree p i := γ.source ▸ hγ 0
  let s₀ := Path.segment ((centres p i, 0) : ℂ × ℝ) (centres p i, 1 / 2)
  let s₁ := Path.segment ((centres p i, 3 / 4) : ℂ × ℝ) (centres p i, 1)
  let g₀ := atHeight γ (1 / 2)
  let g₁ := atHeight γ.symm (3 / 4)
  have hlow : otherFree p i ×ˢ Icc (0 : ℝ) (1 / 2) ⊆ D.squeeze.free := fun x hx =>
    outer_mem_free hx.1 ⟨hx.2.1, by linarith [hx.2.2]⟩ fun h => by linarith [h.1, hx.2.2]
  have hhigh : otherFree p i ×ˢ Icc (3 / 4 : ℝ) 1 ⊆ D.squeeze.free := fun x hx =>
    outer_mem_free hx.1 ⟨by linarith [hx.2.1], hx.2.2⟩ fun h => by linarith [h.2, hx.2.1]
  have k0 : ∀ t, ((s₀.trans g₀) t).1 = (Path.refl _).trans γ t ∧
      ((s₀.trans g₀) t).2 ∈ Icc (0 : ℝ) (1 / 2) := fun t => by
    simp only [Path.trans_apply]
    split_ifs
    · exact vertical_mem (by norm_num) _
    · exact ⟨rfl, by simp [g₀, atHeight_apply]⟩
  have k1 : ∀ t, ((g₁.trans s₁) t).1 = γ.symm.trans (Path.refl _) t ∧
      ((g₁.trans s₁) t).2 ∈ Icc (3 / 4 : ℝ) 1 := fun t => by
    simp only [Path.trans_apply]
    split_ifs
    · exact ⟨rfl, by simp [g₁, atHeight_apply]; norm_num⟩
    · exact vertical_mem (by norm_num) _
  have hl : lo.HomotopicIn D.squeeze.free (s₀.trans g₀) :=
    (homotopicIn_of_fst (convex_Icc 0 (1 / 2)) (fun t => (hlo t).2) (fun t => (k0 t).2)
      (fun t => (hlo t).1) (fun t => (k0 t).1)
      (hπ.trans (Path.HomotopicIn.refl_trans hγ).symm)).mono hlow
  have hh : hi.HomotopicIn D.squeeze.free (g₁.trans s₁) :=
    (homotopicIn_of_fst (convex_Icc (3 / 4) 1) (fun t => (hhi t).2) (fun t => (k1 t).2)
      (fun t => (hhi t).1) (fun t => (k1 t).1)
      (hπ'.trans (Path.HomotopicIn.trans_refl (Path.symm_mem hγ)).symm)).mono hhigh
  obtain ⟨hs₀, hg₀⟩ := Path.mem_of_trans hl.mem_right
  obtain ⟨hg₁, hs₁⟩ := Path.mem_of_trans hh.mem_right
  exact (hl.hcomp ((Path.HomotopicIn.refl hM).hcomp hh)).trans
    ((Path.HomotopicIn.assoc hs₀ hg₀ (Path.trans_mem hM (Path.trans_mem hg₁ hs₁))).trans
      ((Path.HomotopicIn.refl hs₀).hcomp
        (((Path.HomotopicIn.refl hg₀).hcomp (Path.HomotopicIn.assoc hM hg₁ hs₁).symm).trans
          (Path.HomotopicIn.assoc hg₀ (Path.trans_mem hM hg₁) hs₁).symm)))

/-- The inverse of the class of a loop is that of the reversed loop. -/
theorem loopConfigClass_symm {γ : Path (centres p i) (centres p i)}
    (hγ : ∀ t, γ t ∈ otherFree p i) :
    (loopConfigClass i γ hγ)⁻¹ = loopConfigClass i γ.symm (Path.symm_mem hγ) := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [← loopConfigClass_trans hγ (Path.symm_mem hγ),
    loopConfigClass_congr (Path.HomotopicIn.trans_symm hγ), loopConfigClass_refl]

/-- **Conjugation by a loop**: the loop runs below and its reverse above. -/
theorem conj_insertClass {γ : Path (centres p i) (centres p i)} (hγ : ∀ t, γ t ∈ otherFree p i)
    {R : Path ((centres p i, 0) : ℂ × ℝ) (centres p i, 1)} (hR : ∀ t, R t ∈ D.free) :
    ∃ h, loopConfigClass i γ hγ * Config.insertClass R D hR * (loopConfigClass i γ hγ)⁻¹ =
      Config.insertClass ((atHeight γ 0).trans (R.trans (atHeight γ.symm 1))) D h := by
  have hf : ∀ t, ((atHeight γ 0).trans (R.trans (atHeight γ.symm 1))) t ∈ D.free :=
    Path.trans_mem (fun s => face_mem_free (x := (γ s, 0)) (hγ s) (Or.inl rfl))
      (Path.trans_mem hR fun s => face_mem_free (x := (γ.symm s, 1)) (hγ _) (Or.inr rfl))
  refine ⟨hf, ?_⟩
  have hsR := (Config.squeezePath_homotopicIn (z := centres p i) Config.centres_ne_succAbove
    (Path.HomotopicIn.refl hR)).mem_left
  have hsR' := Config.squeezePath_height (z := centres p i) (γ := R) fun s => (hR s).1.2
  set X := Config.insertFree (Config.squeezePath R) D.squeeze hsR hsR' with hX
  have hXi : X.path i = Config.squeezePath R := Config.insertFree_path_self hsR hsR'
  have hXj : ∀ j, X.path (i.succAbove j) = D.squeeze.path j := Config.insertFree_path hsR hsR'
  -- the middle path and the paths below and above
  set Q₁ := (atHeight γ 0).trans ((Config.squeezePath R).trans (atHeight γ.symm 1)) with hQ₁
  set Q := Config.squeezePath ((atHeight γ 0).trans (R.trans (atHeight γ.symm 1))) with hQ
  have hQ₁f : ∀ t, Q₁ t ∈ D.squeeze.free :=
    Path.trans_mem (fun s => face_mem_free (x := (γ s, 0)) (hγ s) (Or.inl rfl))
      (Path.trans_mem hsR fun s => face_mem_free (x := (γ.symm s, 1)) (hγ _) (Or.inr rfl))
  have hband : ∀ (x : Path ((centres p i, 0) : ℂ × ℝ) (centres p i, 1)),
      Config.squeezePath ((atHeight γ 0).trans (x.trans (atHeight γ.symm 1))) =
        (Path.segment ((centres p i, 0) : ℂ × ℝ) (centres p i, 1 / 2)).trans
          (((atHeight γ (1 / 2)).trans (((x.map Config.band.continuous).cast
            (by simp [Config.band_apply]) (by simp [Config.band_apply]; norm_num)).trans
              (atHeight γ.symm (3 / 4)))).trans
            (Path.segment ((centres p i, 3 / 4) : ℂ × ℝ) (centres p i, 1))) := fun x => by
    ext1; funext t
    simp only [Config.squeezePath, Path.trans_apply, Path.cast_coe, Path.map_coe, comp_apply]
    split_ifs <;> first | rfl | (simp only [Config.band_apply, atHeight_apply]; norm_num)
  have hmid : ∀ (x : Path ((centres p i, 0) : ℂ × ℝ) (centres p i, 1))
      (E : Config (centres (i.succAboveEmb.trans p))), (∀ t, x t ∈ E.free) →
      ∀ t, ((x.map Config.band.continuous).cast (x' := ((centres p i, 1 / 2) : ℂ × ℝ))
        (y' := ((centres p i, 3 / 4) : ℂ × ℝ)) (by simp [Config.band_apply])
        (by simp [Config.band_apply]; norm_num)) t ∈ E.squeeze.free := fun x E hx t =>
    Config.band_mem_free_squeeze (hx t)
  have h1 : Q₁.HomotopicIn D.squeeze.free Q := by
    obtain ⟨M, hM, hMe⟩ : ∃ M : Path ((centres p i, 1 / 2) : ℂ × ℝ) (centres p i, 3 / 4),
        (∀ t, M t ∈ D.squeeze.free) ∧ Config.squeezePath R =
          (Path.segment ((centres p i, 0) : ℂ × ℝ) (centres p i, 1 / 2)).trans
            (M.trans (Path.segment ((centres p i, 3 / 4) : ℂ × ℝ) (centres p i, 1))) ∧
        Config.squeezePath ((atHeight γ 0).trans (R.trans (atHeight γ.symm 1))) =
          (Path.segment ((centres p i, 0) : ℂ × ℝ) (centres p i, 1 / 2)).trans
            (((atHeight γ (1 / 2)).trans (M.trans (atHeight γ.symm (3 / 4)))).trans
              (Path.segment ((centres p i, 3 / 4) : ℂ × ℝ) (centres p i, 1))) :=
      ⟨_, hmid R D hR, rfl, hband R⟩
    rw [hQ₁, hQ, hMe.1, hMe.2]
    rw [hMe.1] at hsR
    obtain ⟨hu, hMv⟩ := Path.mem_of_trans hsR
    obtain ⟨-, hv⟩ := Path.mem_of_trans hMv
    have hg : ∀ t, atHeight γ 0 t ∈ D.squeeze.free :=
      fun t => face_mem_free (x := (γ t, 0)) (hγ t) (Or.inl rfl)
    have hg' : ∀ t, atHeight γ.symm 1 t ∈ D.squeeze.free :=
      fun t => face_mem_free (x := (γ.symm t, 1)) (hγ _) (Or.inr rfl)
    refine (((Path.HomotopicIn.refl hg).hcomp (((Path.HomotopicIn.assoc hu hMv hg').trans
      ((Path.HomotopicIn.refl hu).hcomp (Path.HomotopicIn.assoc hM hv hg'))))).trans
      (Path.HomotopicIn.assoc hg hu (Path.trans_mem hM (Path.trans_mem hv hg'))).symm).trans ?_
    refine outer_homotopicIn hγ (π := γ.trans (Path.refl _)) (π' := (Path.refl _).trans γ.symm)
      (fun t => ?_) (fun t => ?_) (Path.HomotopicIn.trans_refl hγ)
      (Path.HomotopicIn.refl_trans (Path.symm_mem hγ)) hM
    all_goals simp only [Path.trans_apply]; split_ifs
    · exact ⟨rfl, by simp [atHeight_apply]⟩
    · exact vertical_mem (by norm_num) _
    · exact vertical_mem (by norm_num) _
    · exact ⟨rfl, by simp [atHeight_apply]; norm_num⟩
  -- the stack with the loops, and the two squeezed configurations
  rw [loopConfigClass_symm hγ, mul_assoc]
  show ConfigClass.mk _ * (ConfigClass.mk X * ConfigClass.mk _) = _
  rw [ConfigClass.mk_mul_mk, ConfigClass.mk_mul_mk]
  set Lo := loopConfig i γ hγ with hLo
  set Hi := loopConfig i γ.symm (Path.symm_mem hγ) with hHi
  have hj : ∀ j t, (Lo.stack (X.stack Hi)).path (i.succAbove j) t =
      D.squeeze.squeeze.path j t := fun j t => by
    show Config.stackPath _ _ _ t = Config.stackPath _ _ _ t
    rw [Config.stackPath_apply, Config.stackPath_apply]
    split_ifs
    · rw [hLo, loopConfig_path_of_ne γ hγ (Fin.succAbove_ne i j)]
      rfl
    · show Config.upper (Config.stackPath _ _ _ _) = Config.upper (Config.stackPath _ _ _ _)
      rw [Config.stackPath_apply, Config.stackPath_apply]
      split_ifs
      · rw [hXj]; rfl
      · rw [hHi, loopConfig_path_of_ne γ.symm _ (Fin.succAbove_ne i j)]
        rfl
  have hQf := (Config.squeezePath_homotopicIn (z := centres p i) Config.centres_ne_succAbove
    (Path.HomotopicIn.refl hf)).mem_left
  have hQh := Config.squeezePath_height (z := centres p i)
    (γ := (atHeight γ 0).trans (R.trans (atHeight γ.symm 1))) fun s => (hf s).1.2
  set Z := Config.insertFree Q D.squeeze hQf hQh with hZ
  have hright : Config.insertClass ((atHeight γ 0).trans (R.trans (atHeight γ.symm 1))) D hf =
      Config.insertClass (Config.squeezePath Q) D.squeeze.squeeze
        (Config.squeezePath_homotopicIn Config.centres_ne_succAbove
          (Path.HomotopicIn.refl hQf)).mem_left := by
    show ConfigClass.mk Z = _
    rw [← Config.mk_squeeze Z]
    exact Config.mk_eq_insertClass _
      (fun t => by rw [Config.squeeze_path, hZ, Config.insertFree_path_self])
      (fun j t => by
        rw [Config.squeeze_path, hZ, Config.insertFree_path]
        exact congrArg (· t) (Config.squeeze_path D.squeeze j).symm) _
  have hmX := hmid (Config.squeezePath R) D.squeeze hsR
  obtain ⟨lo, hi, hlo, hhi, hS⟩ : ∃ (lo : Path ((centres p i, 0) : ℂ × ℝ) (centres p i, 1 / 2))
      (hi : Path ((centres p i, 3 / 4) : ℂ × ℝ) (centres p i, 1)),
      (∀ t, (lo t).1 = γ t ∧ (lo t).2 ∈ Icc (0 : ℝ) (1 / 2)) ∧
      (∀ t, (hi t).1 = γ.symm t ∧ (hi t).2 ∈ Icc (3 / 4 : ℝ) 1) ∧
      (Lo.stack (X.stack Hi)).path i = lo.trans
        ((((Config.squeezePath R).map Config.band.continuous).cast
          (by simp [Config.band_apply]) (by simp [Config.band_apply]; norm_num)).trans hi) := by
    refine ⟨((Lo.path i).map Config.lower.continuous).cast (by simp [Config.lower])
        (by simp [Config.lower]),
      ((Hi.path i).map (Config.upper.comp Config.upper).continuous).cast
        (by simp [Config.upper]; norm_num) (by simp [Config.upper]; norm_num),
      fun t => ?_, fun t => ?_, ?_⟩
    · show (Config.lower (Lo.path i t)).1 = _ ∧ (Config.lower (Lo.path i t)).2 ∈ _
      rw [hLo, loopConfig_path_self]
      refine ⟨rfl, ?_⟩
      simp only [Config.lower, ContinuousMap.coe_mk]
      exact ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
    · show (Config.upper (Config.upper (Hi.path i t))).1 = _ ∧
        (Config.upper (Config.upper (Hi.path i t))).2 ∈ _
      rw [hHi, loopConfig_path_self]
      refine ⟨rfl, ?_⟩
      simp only [Config.upper, ContinuousMap.coe_mk]
      exact ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
    · ext1; funext t
      show Config.stackPath _ _ i t = _
      rw [Config.stackPath_apply, Path.trans_apply]
      split_ifs
      · rfl
      · show Config.upper (Config.stackPath X Hi i _) = _
        rw [Config.stackPath_apply, Path.trans_apply]
        split_ifs
        · rw [hXi]; rfl
        · rfl
  have hfin : ((Lo.stack (X.stack Hi)).path i).HomotopicIn D.squeeze.squeeze.free
      (Config.squeezePath Q) := by
    rw [hS]
    refine (outer_homotopicIn hγ hlo hhi (Path.HomotopicIn.refl hγ)
      (Path.HomotopicIn.refl (Path.symm_mem hγ)) hmX).trans ?_
    rw [← hband]
    exact Config.squeezePath_homotopicIn Config.centres_ne_succAbove h1
  rw [Config.mk_eq_insertClass _ (fun t => rfl) hj hfin.mem_left,
    Config.insertClass_congr hfin, hright]

/-- **Changing the arc**: the detours along two paths differ by a conjugation in the kernel of
deleting the strand. -/
theorem exists_detourClass_conj {w v : ℂ} (hw : ‖w‖ = 1) (hv : ‖v‖ = 1)
    {α : Path (centres p i) v} (hα : ∀ t, α t ∈ otherFree p i)
    {ω : Path (centres p i) w} (hω : ∀ t, ω t ∈ otherFree p i) :
    ∃ (γ : Path (centres p i) (centres p i)) (hγ : ∀ t, γ t ∈ otherFree p i),
      ∀ (D : Config (centres (i.succAboveEmb.trans p))) (hD : ∀ j t, ‖(D.path j t).1‖ < 1),
        detourClass D ω (detour_mem hw hω hD) = loopConfigClass i γ hγ *
          detourClass D α (detour_mem hv hα hD) * (loopConfigClass i γ hγ)⁻¹ := by
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]; norm_num
  obtain ⟨arc, harc⟩ : ∃ arc : Path w v, ∀ t, ‖arc t‖ = 1 := by
    have h := (isPathConnected_sphere hrank (0 : ℂ) zero_le_one).joinedIn w
      (mem_sphere_zero_iff_norm.2 hw) v (mem_sphere_zero_iff_norm.2 hv)
    exact ⟨h.somePath, fun t => mem_sphere_zero_iff_norm.1 (h.somePath_mem t)⟩
  have harcF : ∀ t, arc t ∈ otherFree p i := fun t =>
    ⟨mem_closedBall_zero_iff.2 (harc t).le, fun ⟨k, _, e⟩ =>
      (mem_ball_zero_iff.1 (centres_mem_ball p k)).ne (e ▸ harc t)⟩
  have hα' := Path.symm_mem hα
  let γ : Path (centres p i) (centres p i) := ω.trans (arc.trans α.symm)
  have hγ : ∀ t, γ t ∈ otherFree p i := Path.trans_mem hω (Path.trans_mem harcF hα')
  refine ⟨γ, hγ, fun D hD => ?_⟩
  obtain ⟨h, e⟩ := conj_insertClass hγ (detour_mem hv hα hD)
  rw [detourClass, detourClass, e]
  refine (Config.insertClass_congr ?_).symm
  have hγα : (γ.trans α).HomotopicIn (otherFree p i) (ω.trans arc) :=
    (Path.HomotopicIn.assoc hω (Path.trans_mem harcF hα') hα).trans
      ((Path.HomotopicIn.refl hω).hcomp ((Path.HomotopicIn.assoc harcF hα' hα).trans
        (((Path.HomotopicIn.refl harcF).hcomp (Path.HomotopicIn.symm_trans hα)).trans
          (Path.HomotopicIn.trans_refl harcF))))
  -- in a face, homotopic paths give homotopic paths at that height
  have hface : ∀ {x y : ℂ} {h : ℝ}, h = 0 ∨ h = 1 → ∀ {u u' : Path x y},
      u.HomotopicIn (otherFree p i) u' → (atHeight u h).HomotopicIn D.free (atHeight u' h) :=
    fun hh _ _ hu => hu.map_mapsTo ⟨fun z => (z, _), by fun_prop⟩
      (fun z hz => face_mem_free (x := (z, _)) hz hh) (fun t => rfl) fun t => rfl
  have hmap : ∀ {x y z : ℂ} (u : Path x y) (u' : Path y z) (h : ℝ),
      atHeight (u.trans u') h = (atHeight u h).trans (atHeight u' h) := fun u u' h => by
    ext1; funext t
    simp only [atHeight_apply, Path.trans_apply]
    split_ifs <;> rfl
  have hlow := hface (Or.inl rfl) hγα
  have hhigh := hface (Or.inr rfl) hγα.symm₂
  rw [Path.trans_symm γ α, Path.trans_symm ω arc, hmap α.symm γ.symm 1,
    hmap arc.symm ω.symm 1] at hhigh
  rw [hmap γ α 0, hmap ω arc 0] at hlow
  set V := Path.segment ((v, 0) : ℂ × ℝ) (v, 1)
  set W := Path.segment ((w, 0) : ℂ × ℝ) (w, 1)
  have hcirc : ∀ x : ℂ × ℝ, x.1 ∈ Metric.sphere (0 : ℂ) 1 → x.2 ∈ Icc (0 : ℝ) 1 → x ∈ D.free :=
    fun x h1 h2 => Config.mem_free_of_norm hD
      ⟨Metric.sphere_subset_closedBall h1, h2⟩ (mem_sphere_zero_iff_norm.1 h1)
  have hS : ∀ t, arc t ∈ Metric.sphere (0 : ℂ) 1 := fun t => mem_sphere_zero_iff_norm.2 (harc t)
  have kk : ∀ t, (((atHeight arc 0).trans (V.trans (atHeight arc.symm 1))) t).1 =
      (arc.trans ((Path.refl v).trans arc.symm)) t ∧
      (((atHeight arc 0).trans (V.trans (atHeight arc.symm 1))) t).2 ∈ Icc (0 : ℝ) 1 := fun t => by
    simp only [Path.trans_apply]
    split_ifs
    · exact ⟨rfl, by simp [atHeight_apply]⟩
    · exact vertical_mem zero_le_one _
    · exact ⟨rfl, by simp [atHeight_apply]⟩
  have hturn : ((atHeight arc 0).trans (V.trans (atHeight arc.symm 1))).HomotopicIn D.free W :=
    (homotopicIn_of_fst (convex_Icc 0 1) (fun t => (kk t).2)
      (fun t => (vertical_mem (z := w) zero_le_one t).2) (fun t => (kk t).1) (π' := Path.refl w)
      (fun t => (vertical_mem (z := w) zero_le_one t).1)
      (((Path.HomotopicIn.refl hS).hcomp (Path.HomotopicIn.refl_trans (Path.symm_mem hS))).trans
        (Path.HomotopicIn.trans_symm hS))).mono fun x hx => hcirc x hx.1 hx.2
  obtain ⟨hγ₀, hα₀⟩ := Path.mem_of_trans hlow.mem_left
  obtain ⟨hω₀, harc₀⟩ := Path.mem_of_trans hlow.mem_right
  obtain ⟨hα₁, hγ₁⟩ := Path.mem_of_trans hhigh.mem_left
  obtain ⟨harc₁, hω₁⟩ := Path.mem_of_trans hhigh.mem_right
  obtain ⟨-, hV'⟩ := Path.mem_of_trans hturn.mem_left
  obtain ⟨hV, -⟩ := Path.mem_of_trans hV'
  have hVα := Path.trans_mem hV hα₁
  refine ((Path.HomotopicIn.refl hγ₀).hcomp
    ((Path.HomotopicIn.assoc hα₀ hVα hγ₁).trans
      ((Path.HomotopicIn.refl hα₀).hcomp ((Path.HomotopicIn.assoc hV hα₁ hγ₁).trans
        ((Path.HomotopicIn.refl hV).hcomp hhigh))))).trans ?_
  refine ((Path.HomotopicIn.assoc hγ₀ hα₀
    (Path.trans_mem hV (Path.trans_mem harc₁ hω₁))).symm.trans
      (hlow.hcomp (Path.HomotopicIn.refl (Path.trans_mem hV (Path.trans_mem harc₁ hω₁))))).trans ?_
  exact (Path.HomotopicIn.assoc hω₀ harc₀ (Path.trans_mem hV (Path.trans_mem harc₁ hω₁))).trans
    ((Path.HomotopicIn.refl hω₀).hcomp ((((Path.HomotopicIn.refl harc₀).hcomp
      (Path.HomotopicIn.assoc hV harc₁ hω₁).symm).trans
      (Path.HomotopicIn.assoc harc₀ (Path.trans_mem hV harc₁) hω₁).symm).trans
      (hturn.hcomp (Path.HomotopicIn.refl hω₁))))

end LinkHomotopy

end
