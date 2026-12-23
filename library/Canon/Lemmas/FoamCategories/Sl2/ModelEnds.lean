/-
The model of foams keeps the colourings of the ends.
-/
import Canon.Lemmas.FoamCategories.Sl2.FoamModel.Action
import Canon.Lemmas.FoamCategories.Sl2.ModelPaths

/-!
# Foams keep the ends

A foam between two ladders sends a colouring of the lower one to colourings of the upper one with
the same colourings of the two ends.  So where there is at most one such colouring, a foam acts by
one scalar.

## Main results

* `FoamCat.Sl2.pathOp_keeps_ends`: foams keep the ends.
* `FoamCat.Sl2.exists_smul_single`: the scalar of a foam into a ladder with at most one colouring.
-/

noncomputable section

open PresentedBicategory

namespace FoamCat.Sl2

variable {m : ℕ} {K : Type*} [Field K] {x : Bool → K} {b : Option (Labels m)}
  {u v : List (Rung m)}

/-- A foam sends a path to paths with the same two ends. -/
theorem pathOp_keeps_ends {c : Cell m} (hc : c ∈ foamCells b u v) {s : List (Colouring m)}
    (hs : IsPath Colouring.fits Colouring.rungMove b u s) :
    pathOp ℤ (Colouring.genOp x) c (Finsupp.single s 1) ∈
      Finsupp.supported K K {t | IsPath Colouring.fits Colouring.rungMove b v t ∧
        t.head? = s.head? ∧ t.getLast? = s.getLast?} := by
  induction hc using Submodule.span_induction with
  | mem c hc =>
    obtain ⟨d, hd, rfl⟩ := hc
    induction d generalizing u s with
    | nil =>
      rw [isDiag_nil_iff] at hd
      subst hd
      rw [List.map_nil, List.prod_nil, pathOp_one, LinearMap.id_apply]
      exact Finsupp.single_mem_supported K 1
        (s := {t | IsPath Colouring.fits Colouring.rungMove b u t ∧
          t.head? = s.head? ∧ t.getLast? = s.getLast?}) ⟨hs, rfl, rfl⟩
    | cons l d ih =>
      obtain ⟨h1, h2, rfl, h4⟩ := isDiag_cons_iff.1 hd
      rw [List.map_cons, List.prod_cons, pathOp_mul, LinearMap.comp_apply, pathOp_ι]
      obtain ⟨pre, mid, post, rfl, hpre, hpost, hmid, hrep⟩ :=
        hs.exists_context Colouring.fits_step
      rw [labelOp_single_context _ _ hpre hpost]
      rw [← h1] at hmid
      have hg := Colouring.genOp_mem (x := x) l.2.1 mid hmid
      rw [Finsupp.mem_supported] at hg
      rw [← Finsupp.sum_single (Colouring.genOp x l.2.1 mid)]
      simp only [Finsupp.sum, map_sum]
      refine Submodule.sum_mem _ fun t ht => ?_
      obtain ⟨hchain, hhead, hlast⟩ := hg ht
      rw [← Finsupp.smul_single_one t, map_smul, embed_single, map_smul]
      refine Submodule.smul_mem _ _ ?_
      refine Finsupp.supported_mono ?_ (ih (hrep _ t hchain hhead hlast) h4)
      rintro r ⟨hr, hr₁, hr₂⟩
      refine ⟨hr, hr₁.trans (head_eq hhead), hr₂.trans (last_eq hlast)⟩
  | zero => simp
  | add c c' _ _ ih ih' =>
    rw [map_add, LinearMap.add_apply]
    exact add_mem ih ih'
  | smul r c _ ih =>
    rw [map_smul, LinearMap.smul_apply, ← Int.cast_smul_eq_zsmul K]
    exact Submodule.smul_mem _ _ ih
where
  /-- A context keeps equal first entries. -/
  head_eq {α : Type} {pre t t' post : List α} (h : t'.head? = t.head?) :
      (pre ++ t' ++ post).head? = (pre ++ t ++ post).head? := by
    simp only [List.head?_append, h]
  /-- A context keeps equal last entries. -/
  last_eq {α : Type} {pre t t' post : List α} (h : t'.getLast? = t.getLast?) :
      (pre ++ t' ++ post).getLast? = (pre ++ t ++ post).getLast? := by
    simp only [List.getLast?_append, h]

variable {μ : Labels m} {L R : Colouring m}

/-- A coloured path over the labels of its ladder is a path of the model. -/
theorem isPath_of_coloured (hR : HasLabels R μ) (s : ColouredPaths u L R) :
    IsPath Colouring.fits Colouring.rungMove (some μ) u s.1 :=
  ⟨isChain_colour_iff.1 s.2.1, R, s.2.2.2, congrArg some (labels_eq_iff.2 hR).symm⟩

/-- A foam from `u` to `v` sends a colouring of `u` to a multiple of the only colouring of `v`
with the same ends. -/
theorem exists_smul_single {c : Cell m} (hc : c ∈ foamCells (some μ) u v) (hR : HasLabels R μ)
    [Subsingleton (ColouredPaths v L R)] (s : ColouredPaths u L R) (t : ColouredPaths v L R) :
    ∃ r : K, pathOp ℤ (Colouring.genOp x) c (Finsupp.single s.1 1) =
      r • Finsupp.single t.1 1 := by
  have h := pathOp_keeps_ends (x := x) hc (isPath_of_coloured hR s)
  refine ⟨pathOp ℤ (Colouring.genOp x) c (Finsupp.single s.1 1) t.1, ?_⟩
  rw [Finsupp.smul_single_one]
  refine Finsupp.eq_single_iff.2 ⟨?_, rfl⟩
  intro r hr
  obtain ⟨hr₁, hr₂, hr₃⟩ := (Finsupp.mem_supported K _).1 h hr
  rw [s.2.2.1] at hr₂
  rw [s.2.2.2] at hr₃
  let r' : ColouredPaths v L R := ⟨r, isChain_colour_iff.2 hr₁.1, hr₂, hr₃⟩
  rw [Finset.mem_singleton, ← Subsingleton.elim r' t]

end FoamCat.Sl2
