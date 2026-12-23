import Canon.Lemmas.FoamCategories.Kirby.DottedTLMoves
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Natural transformations out of the shifted dotted Temperley–Lieb category

Every morphism of degree zero is a combination of composites of generators among parallel
strands, so a family of maps between two linear functors is natural as soon as it commutes with
the generators.

## Main results

* `FoamCat.ShiftedDottedTL.hom_induction`: the induction principle.
* `FoamCat.ShiftedDottedTL.naturality_of_gen`: the criterion.
-/

noncomputable section

namespace FoamCat.ShiftedDottedTL

open CategoryTheory PresentedBicategory

variable {k : Type} [CommRing k]

/-- Every object is a shifted tensor power. -/
theorem exists_eq_obj (X : ShiftedDottedTL k) : ∃ t n, X = obj k t n :=
  ⟨X.2, X.1.1.length, Prod.ext (Subtype.ext
    (DottedTL.eq_of_length_eq List.length_replicate.symm)) rfl⟩

/-- A property of morphisms that holds for identities and is closed under linear combinations
and under a generator before, holds for all morphisms. -/
theorem hom_induction {P : ∀ (t s : ℤ) (n m : ℕ), (obj k t n ⟶ obj k s m) → Prop}
    (id : ∀ t n, P t t n n (𝟙 _)) (zero : ∀ t s n m, P t s n m 0)
    (add : ∀ t s n m f g, P t s n m f → P t s n m g → P t s n m (f + g))
    (smul : ∀ t s n m (c : k) f, P t s n m f → P t s n m (c • f))
    (gen : ∀ t u s n n' m (g : DottedTLGen) (a b : ℕ) (hn : a + g.dom + b = n)
      (hn' : a + g.cod + b = n') (hd : g.degree = t - u) (f : obj k u n' ⟶ obj k s m),
      P u s n' m f → P t s n m (ShiftedDottedTL.gen g a b hn hn' hd ≫ f))
    {t s : ℤ} {n m : ℕ} (f : obj k t n ⟶ obj k s m) : P t s n m f := by
  -- one diagram
  have diag : ∀ (d : List (Layer Unit DottedTLGen)) (t : ℤ) (n : ℕ)
      (hd : IsDiag (fun (_ _ : Unit) => ()) (fun (_ : DottedTLGen) => ()) DottedTL.source
        DottedTL.target () (DottedTL.word n) (DottedTL.word m) d)
      (hdeg : layersDeg DottedTLGen.degree d = t - s)
      (h : DottedTL.hom (k := k) d hd ∈
        Bicategory.Grading.deg (DottedTL.obj k n) (DottedTL.obj k m) (t - s)),
      P t s n m ⟨DottedTL.hom d hd, h⟩ := by
    intro d
    induction d with
    | nil =>
      intro t n hd hdeg h
      obtain rfl : n = m := by
        have := congrArg List.length (show DottedTL.word n = DottedTL.word m from hd)
        simpa [DottedTL.word] using this
      obtain rfl : t = s := sub_eq_zero.1 (by simpa [layersDeg] using hdeg.symm)
      exact id t n
    | cons l d ih =>
      obtain ⟨u, g, v⟩ := l
      intro t n hd hdeg h
      obtain ⟨h₁, h₂, hx, hrest⟩ := hd
      have hu : u = DottedTL.word u.length := DottedTL.eq_of_length_eq (by simp [DottedTL.word])
      have hv : v = DottedTL.word v.length := DottedTL.eq_of_length_eq (by simp [DottedTL.word])
      have hn : u.length + g.dom + v.length = n := by
        simpa [DottedTL.source, DottedTL.word, Nat.add_assoc] using
          (congrArg List.length hx).symm
      have hw : u ++ DottedTL.target g ++ v = DottedTL.word (u.length + g.cod + v.length) :=
        DottedTL.eq_of_length_eq (by simp [DottedTL.target, DottedTL.word, Nat.add_assoc])
      rw [layersDeg_cons] at hdeg
      obtain ⟨w, hw'⟩ : ∃ w, t - w = g.degree := ⟨t - g.degree, sub_sub_cancel t _⟩
      have hrest' : IsDiag (fun (_ _ : Unit) => ()) (fun (_ : DottedTLGen) => ())
          DottedTL.source DottedTL.target () (DottedTL.word (u.length + g.cod + v.length))
          (DottedTL.word m) d := hw ▸ hrest
      have hdeg' : layersDeg DottedTLGen.degree d = w - s := by
        simp only at hdeg
        omega
      have hmem : DottedTL.hom (k := k) d hrest' ∈ Bicategory.Grading.deg
          (DottedTL.obj k (u.length + g.cod + v.length)) (DottedTL.obj k m) (w - s) :=
        mk_mem_grading_deg _ _ _ (mem_homogeneousPart_of_eq (prod_mem_homogeneousPart d) hdeg')
      let r : obj k w (u.length + g.cod + v.length) ⟶ obj k s m :=
        ⟨DottedTL.hom d hrest', hmem⟩
      have hval : DottedTL.hom (k := k) (n := n) (m := m) ((u, g, v) :: d)
            ⟨h₁, h₂, hx, hrest⟩ =
          DottedTL.gen g u.length v.length hn rfl ≫ DottedTL.hom d hrest' := by
        rw [DottedTL.gen, DottedTL.hom_comp]
        refine cell_congr (congrArg (DottedTL.diagram k) ?_)
        change (u, g, v) :: d =
          (DottedTL.word u.length, g, DottedTL.word v.length) :: d
        rw [← hu, ← hv]
      have e : (⟨DottedTL.hom ((u, g, v) :: d) ⟨h₁, h₂, hx, hrest⟩, h⟩ :
            obj k t n ⟶ obj k s m) =
          ShiftedDottedTL.gen g u.length v.length hn rfl hw'.symm ≫ r :=
        Subtype.ext hval
      rw [e]
      exact gen t w s n _ m g u.length v.length hn rfl hw'.symm _ (ih w _ hrest' hdeg' hmem)
  -- their combinations
  obtain ⟨c, hc, hcn, hη⟩ := (mem_grading_deg_iff _ _).1 f.2
  have comb : ∀ c (hc : c ∈ cells k (fun (_ _ : Unit) => ()) (fun (_ : DottedTLGen) => ())
      DottedTL.source DottedTL.target () (DottedTL.obj k n).1 (DottedTL.obj k m).1),
      ∃ h, P t s n m ⟨cell (DottedTL.obj k n) (DottedTL.obj k m)
        (proj k DottedTLGen.degree (t - s) c) (proj_mem_cells _ hc _), h⟩ := by
    intro c hc
    induction hc using Submodule.span_induction with
    | zero =>
      have e : cell (DottedTL.obj k n) (DottedTL.obj k m)
          (proj k DottedTLGen.degree (t - s) 0) (proj_mem_cells _ (zero_mem _) _) = 0 :=
        (cell_congr (map_zero _)).trans (cell_zero _ _)
      exact ⟨e ▸ zero_mem _, by convert zero t s n m; exact Subtype.ext e⟩
    | add a b ha hb iha ihb =>
      obtain ⟨h₁, hP₁⟩ := iha
      obtain ⟨h₂, hP₂⟩ := ihb
      have e : cell (DottedTL.obj k n) (DottedTL.obj k m)
          (proj k DottedTLGen.degree (t - s) (a + b)) (proj_mem_cells _ (add_mem ha hb) _) =
          cell _ _ _ (proj_mem_cells _ ha _) + cell _ _ _ (proj_mem_cells _ hb _) :=
        (cell_congr (map_add _ a b)).trans (cell_add _ _)
      exact ⟨e ▸ add_mem h₁ h₂, by convert add t s n m _ _ hP₁ hP₂; exact Subtype.ext e⟩
    | smul r a ha iha =>
      obtain ⟨h₁, hP₁⟩ := iha
      have e : cell (DottedTL.obj k n) (DottedTL.obj k m)
          (proj k DottedTLGen.degree (t - s) (r • a))
            (proj_mem_cells _ (Submodule.smul_mem _ r ha) _) =
          r • cell _ _ _ (proj_mem_cells _ ha _) :=
        (cell_congr (map_smul _ r a)).trans (cell_smul _ _)
      exact ⟨e ▸ smul_mem_deg r h₁, by convert smul t s n m r _ hP₁; exact Subtype.ext e⟩
    | mem c hc =>
      obtain ⟨d, hd, rfl⟩ := hc
      have hp := proj_of_mem (k := k) (prod_mem_homogeneousPart (gdeg := DottedTLGen.degree) d)
        (t - s)
      by_cases hdeg : t - s = layersDeg DottedTLGen.degree d
      · rw [if_pos hdeg] at hp
        have e := cell_congr (f := DottedTL.obj k n) (g := DottedTL.obj k m)
          (hm := proj_mem_cells _ (prod_mem_cells hd) _) (hn := prod_mem_cells hd) hp
        have hmem : DottedTL.hom (k := k) d hd ∈
            Bicategory.Grading.deg (DottedTL.obj k n) (DottedTL.obj k m) (t - s) :=
          mk_mem_grading_deg _ _ _
            (mem_homogeneousPart_of_eq (prod_mem_homogeneousPart d) hdeg.symm)
        refine ⟨e ▸ hmem, ?_⟩
        convert diag d t n hd hdeg.symm hmem using 2
        exact e
      · rw [if_neg hdeg] at hp
        have e := (cell_congr (f := DottedTL.obj k n) (g := DottedTL.obj k m)
          (hm := proj_mem_cells _ (prod_mem_cells hd) _) (hn := zero_mem _) hp).trans
            (cell_zero _ _)
        exact ⟨e ▸ zero_mem _, by convert zero t s n m; exact Subtype.ext e⟩
  obtain ⟨_, this⟩ := comb c hc
  convert this using 1
  refine Subtype.ext (hη.symm.trans (cell_congr ?_))
  rw [proj_of_mem hcn, if_pos rfl]

/-- A family of maps commuting with the generators is natural. -/
theorem naturality_of_gen {C : Type*} [Category C] [Preadditive C] [Linear k C]
    {F G : ShiftedDottedTL k ⥤ C} [F.Additive] [G.Additive] [F.Linear k] [G.Linear k]
    (α : ∀ X, F.obj X ⟶ G.obj X)
    (h : ∀ (t s : ℤ) (n m : ℕ) (g : DottedTLGen) (a b : ℕ) (hn : a + g.dom + b = n)
      (hm : a + g.cod + b = m) (hd : g.degree = t - s),
      F.map (ShiftedDottedTL.gen g a b hn hm hd) ≫ α (obj k s m) =
        α (obj k t n) ≫ G.map (ShiftedDottedTL.gen g a b hn hm hd))
    {X Y : ShiftedDottedTL k} (f : X ⟶ Y) : F.map f ≫ α Y = α X ≫ G.map f := by
  obtain ⟨t, n, rfl⟩ := exists_eq_obj X
  obtain ⟨s, m, rfl⟩ := exists_eq_obj Y
  refine hom_induction (P := fun t s n m f => F.map f ≫ α (obj k s m) = α (obj k t n) ≫ G.map f)
    (fun t n => by simp) (fun t s n m => by simp) (fun t s n m f g hf hg => by simp [hf, hg])
    (fun t s n m c f hf => by simp [hf]) ?_ f
  intro t u s n n' m g a b hn hn' hd f hf
  rw [F.map_comp, G.map_comp, Category.assoc, hf, ← Category.assoc, h, Category.assoc]

end FoamCat.ShiftedDottedTL
