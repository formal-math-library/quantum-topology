/-
The foam 2-category is presented by foams in space, isotopies and local relations.
-/
import Canon.Lemmas.FoamCategories.Foam.TwoCategory
import Canon.Lemmas.FoamCategories.SpaceFoam.Classification
import Canon.Lemmas.FoamCategories.SpaceFoam.EquivalentFoams
import Canon.Lemmas.FoamCategories.SpaceFoam.IsotopyMoves
import Canon.Lemmas.FoamCategories.SpaceFoam.SheetLabels

/-!
# The foam 2-category is presented by foams in space, isotopies and local relations

The 2-morphisms of `FoamCat.FoamTwoCategory` are combinations of words of generating foams modulo
`FoamCat.variantRel`, which contains relations of isotopy, `FoamCat.isotopyRel`, and local
relations. Here the relations of isotopy are compared with the isotopies of left-directed foams in
space.

* `FoamCat.SpaceFoam.IsReadAs`: a foam in space is read as a product of generating foams.
* `FoamCat.SpaceFoam.isotopicRel`: isotopic foams in space are equal.
* `FoamCat.SpaceFoam.spaceRel`: isotopic foams in space are equal, and the local relations hold.

## Main results

* `FoamCat.SpaceFoam.ideal_spaceRel`: the relations between words of generating foams are those of
  isotopy in space and the local relations.
* `FoamCat.SpaceFoam.foam_eq_iff`: two combinations of foams are the same 2-morphism exactly when
  they differ by isotopies in space and local relations.
* `FoamCat.SpaceFoam.span_foam_eq_top`: every 2-morphism is a combination of foams in space.

The isotopy classes of foams in space are classified in
`Canon.Lemmas.FoamCategories.SpaceFoam.Classification`.
-/

universe u

open PresentedBicategory

namespace FoamCat.SpaceFoam

section Ideal

variable {k X L G : Type*} [CommRing k] {act : L → X → X} {reg : G → X} {dom cod : G → List L}
  {R R' : X → List L → List L → Set (PreCell k L G)}

/-- Relations that follow from others, at all objects where a word leads. -/
theorem ideal_le_ideal {a : X} (h : ∀ v x y, ∀ ρ ∈ R (wordAct act v a) x y,
    ρ ∈ cells k act reg dom cod (wordAct act v a) x y →
      ρ ∈ ideal k act reg dom cod R' (wordAct act v a) x y) (x y : List L) :
    ideal k act reg dom cod R a x y ≤ ideal k act reg dom cod R' a x y := by
  refine Submodule.span_le.2 ?_
  rintro m ⟨u, v, x', y', ρ, α, β, hR, hρ, hα, hβ, rfl⟩
  exact mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells' hα
    (whisk_mem_ideal u v (hR.elim (h v x' y' ρ · hρ) mem_ideal_of_mem_exch))) hβ

end Ideal

variable {k : Type u} [CommRing k]

/-- The foam `F` in space, which has `N` sheets, is read as the product `m` of generating foams from
the web `X` to the web `Y` on the labels `o`. -/
def IsReadAs {ι : Type} (κ : ι → ℕ × ℕ × ℕ) (N : ℕ) (F : SpaceFoam ι) (o : Option (List ℕ))
    (X Y : List WebStep) (m : FoamCell k) : Prop :=
  ∃ x D y, F.Reads κ (-1) x D 1 y ∧ o = region 0 N (F.openRight N) ∧
    X = web N (F.openRight N) x ∧ Y = web N (F.openRight N) y ∧
    m = pictureCell k N (F.openRight N) D

/-- The relation that isotopic foams in space with labels at most `n` are equal. -/
def isotopicRel (k : Type u) [CommRing k] (n : ℕ) : FoamRelations k := fun o X Y =>
  {ρ | ∃ (ι ι' : Type) (κ : ι → ℕ × ℕ × ℕ) (κ' : ι' → ℕ × ℕ × ℕ) (N : ℕ) (F : SpaceFoam ι)
    (G : SpaceFoam ι') (m m' : FoamCell k), IsIsotopicTo κ κ' N F G ∧ HasLabelsLE N n F ∧
      IsReadAs κ N F o X Y m ∧ IsReadAs κ' N G o X Y m' ∧ ρ = m - m'}

/-- The relations between foams in space: isotopic foams are equal, and the local relations hold,
which are those of `variantRel` that are not relations of isotopy. -/
def spaceRel (k : Type u) [CommRing k] (n : ℕ) (v : Bool) : FoamRelations k := fun o X Y =>
  isotopicRel k n o X Y ∪ variantRel k n v o X Y \ isotopyRel k n o X Y

variable {n : ℕ} {v : Bool} {o : Option (List ℕ)} {X Y : List WebStep} {ρ : FoamCell k}

/-- Isotopic foams in space are equal modulo the relations between words of foams. -/
theorem mem_ideal_of_isotopicRel (h : ρ ∈ isotopicRel k n o X Y) :
    ρ ∈ ideal k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (variantRel k n v) o X Y := by
  obtain ⟨ι, ι', κ, κ', N, F, G, m, m', hFG, hn, ⟨x, D, y, hD, rfl, rfl, rfl, rfl⟩,
    ⟨x', E, y', hE, -, -, -, rfl⟩, rfl⟩ := h
  have hG : G.IsLeftDirected κ' N := by
    obtain ⟨-, -, K, hK, rfl, -⟩ := hFG.symm
    exact hK.isLeftDirected 0
  obtain ⟨e, he, H, hH, rfl, h₁⟩ := hFG
  have := (hH.isLeftDirected 0).finite hD
  obtain ⟨hx, hl⟩ := (hD.hasLabelsLE_iff (hH.isLeftDirected 0)).1 hn
  obtain ⟨rfl, rfl, h⟩ := hH.equivalent hD (h₁ ▸ hE.comp_equiv hG he)
  have hO : G.openRight N = (H 0).openRight N := by
    have h₂ : ∀ k, G.gap k 1 = (H 0).gap k 1 := fun k => by
      rw [← hH.fixed 1 k 1 (.inl (by simp)), h₁]
    simp only [openRight, h₂]
  rw [hO]
  refine ideal_le_ideal (fun _ _ _ ρ h => mem_ideal_of_mem ?_) _ _ (h.foamEq hx hl)
  cases v
  exacts [h, .inl h]

/-- The colours of a level are cuts between the sheets. -/
theorem IsLevel.colour {N : ℕ} {O : Finset ℕ} {x : List ℕ} (h : IsLevel N n O x) :
    ∀ c ∈ x, 0 < c ∧ c < N := by
  induction x with
  | nil => simp
  | cons c x ih => exact List.forall_mem_cons.2 ⟨h.1, ih h.2.2⟩

/-- The layers of a picture with labels at most `n` fit. -/
theorem fit_of_isLayer {N : ℕ} {O : Finset ℕ} {D : List Layer} (h : ∀ l ∈ D, IsLayer N n O l) :
    Fit N O D := fun l hl => ⟨fun c hc => (h l hl).1.colour c (by
  simp only [List.mem_append] at hc ⊢
  tauto), (h l hl).2.2⟩

/-- The open cuts between labels. -/
theorem openCuts_subset {l : List ℕ} (hl : IsLegal n l) : openCuts 0 l ⊆ Finset.Ioo 0 l.sum :=
  fun c hc => Finset.mem_Ioo.2 (by simpa using mem_openCuts_lt (fun a ha => (hl a ha).1) hc)

/-- The open cuts on the right of a row. -/
theorem IsRow.pos_iff {N : ℕ} {O : Finset ℕ} {x : List ℕ} {h : ℕ → ℝ → ℝ} (hh : IsRow N O x h)
    {c : ℕ} (hc : 0 < c ∧ c < N) : 0 < h c 1 ↔ c ∈ O := by
  obtain ⟨xs, -, -, hxs, he⟩ := hh.exists_rowProd
  obtain ⟨e, -, he₀, he⟩ := he c hc.1 hc.2
  have hp : 0 < rowProd xs x c 1 := List.prod_pos fun r hr => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr
    have := (abs_lt.1 (hxs p.1 (List.of_mem_zip hp).1)).2
    split_ifs
    exacts [sub_pos.2 this, one_pos]
  rw [he, mul_pos_iff_of_pos_right hp]
  split_ifs with h
  · simp [h, he₀]
  · simpa [h] using (he₀ 1).le

/-- The open cuts on the right of an isotopy. -/
theorem IsTube.openRight_eq {ι : Type} {κ : ι → ℕ × ℕ × ℕ} {N : ℕ} {O : Finset ℕ} {x : List ℕ}
    {F : ℝ → SpaceFoam ι} {a b : ℕ → ℝ → ℝ} (hF : IsTube κ N F a b) (ha : IsRow N O x a)
    (hO : O ⊆ Finset.Ioo 0 N) (s : ℝ) : (F s).openRight N = O := by
  ext c
  by_cases hc : 0 < c ∧ c < N
  · rw [(hF.isLeftDirected s).mem_openRight_iff hc (-1), hF.below s c _ le_rfl, ha.pos_iff hc]
  · refine iff_of_false (fun h => hc ?_) fun h => hc (Finset.mem_Ioo.1 (hO h))
    exact Finset.mem_Ioo.1 (Finset.mem_filter.1 h).1

/-- Equivalent pictures are equal when isotopic foams in space are. -/
theorem Equivalent.sub_mem_ideal (v : Bool) {N : ℕ} {O : Finset ℕ} (hO : O ⊆ Finset.Ioo 0 N)
    {x y : List ℕ} {D E : List Layer} (h : Equivalent O x y D E) (hD : IsPath x D y)
    (hx : IsLevel N n O x) (hl : ∀ l ∈ D, IsLayer N n O l) :
    pictureCell k N O D - pictureCell k N O E ∈ ideal k (webAct n) FoamGen.reg FoamGen.dom
      FoamGen.cod (spaceRel k n v) (region 0 N O) (web N O x) (web N O y) := by
  induction h with
  | rel D E h =>
    have hE := (h.isLayer_iff hx).1 hl
    obtain ⟨ι, _, κ, F, a, b, hF, ha, hb, h₀, h₁⟩ := h.areIsotopic (fit_of_isLayer hl) hx.colour
    have hs := hF.openRight_eq ha hO
    refine mem_ideal_of_mem (.inl ⟨ι, ι, κ, κ, N, F 0, F 1, _, _,
      ⟨.refl ι, fun _ => rfl, F, hF.toIsIsotopy, rfl, rfl⟩,
      (h₀.hasLabelsLE_iff (hF.isLeftDirected 0)).2 ?_, ⟨x, D, y, h₀, ?_⟩, ⟨x, E, y, h₁, ?_⟩, rfl⟩)
      (sub_mem (pictureCell_mem hD hl) (pictureCell_mem h.2.1 hE))
    all_goals rw [hs]
    exacts [⟨hx, hl⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩]
  | refl D => simp
  | symm D E h ih =>
    rw [← neg_sub]
    exact neg_mem (ih ((Equivalent.isPath_iff h).2 hD) ((Equivalent.isLayer_iff h hx).2 hl))
  | trans D E E' h _ ih ih' =>
    rw [← sub_add_sub_cancel]
    exact add_mem (ih hD hl) (ih' ((Equivalent.isPath_iff h).1 hD)
      ((Equivalent.isLayer_iff h hx).1 hl))

/-- The sum of the coefficients of a combination of words of foams. -/
noncomputable def coeffSum (k : Type u) [CommRing k] : FoamCell k →ₐ[k] k :=
  FreeAlgebra.lift k fun _ => 1

@[simp]
theorem coeffSum_ι (t : PresentedBicategory.Layer WebStep FoamGen) :
    coeffSum k (FreeAlgebra.ι k t) = 1 := FreeAlgebra.lift_ι_apply _ _

@[simp]
theorem coeffSum_whisk (u v : List WebStep) (m : FoamCell k) :
    coeffSum k (whisk k u v m) = coeffSum k m := by
  have h : (coeffSum k).comp (whisk k u v) = coeffSum k := FreeAlgebra.hom_ext (by
    ext t
    simp)
  exact DFunLike.congr_fun h m

@[simp]
theorem coeffSum_placed (u : List WebStep) (L : List ℕ) (π : FoamPiece) (R : List ℕ)
    (v : List WebStep) : coeffSum k (placed k u L π R v) = 1 := by
  unfold placed pieceCell
  split_ifs <;> simp

/-- The relations of isotopy are differences of two words. -/
theorem coeffSum_eq_zero (h : ρ ∈ isotopyRel k n o X Y) : coeffSum k ρ = 0 := by
  have hl : ∀ L w M R z s, coeffSum k (slideLeftVertex k n L w M R z s) = 1 := fun L w M R z s => by
    induction z with
    | nil => simp [slideLeftVertex]
    | cons a z ih => simp [slideLeftVertex, ih]
  have hr : ∀ L M w R z s, coeffSum k (slideRightVertex k n L M w R z s) = 1 :=
      fun L M w R z s => by
    induction z with
    | nil => simp [slideRightVertex]
    | cons a z ih => simp [slideRightVertex, ih]
  rcases h with ⟨L, a, b, R, -, -, -, rfl | rfl⟩ | ⟨L, a, b, R, -, -, -, rfl | rfl⟩ |
    ⟨L, u, M, v, R, -, ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩⟩ | ⟨L, w, M, π, R, -, -, -, rfl⟩ |
    ⟨L, π, M, w, R, -, -, -, rfl⟩ | ⟨L, a, b, c, R, -, ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩⟩
  all_goals simp [hl, hr, mergeAssoc, mergeAssocAlt, mergeCoassoc, mergeCoassocAlt]

/-- The labels of an object of the foam 2-category lie between `1` and `n`. -/
theorem isLegal_of_eraseObject {a : FoamObject n} {l : List ℕ} (h : eraseObject a = some l) :
    IsLegal n l := by
  obtain ⟨b, rfl, rfl⟩ := Option.map_eq_some_iff.1 h
  intro x hx
  obtain ⟨hx, hx₀⟩ := List.mem_filter.1 hx
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
  exact ⟨Nat.pos_of_ne_zero (by simpa using hx₀), Nat.lt_succ_iff.1 i.2⟩

/-- **The relations between words of generating foams are those of isotopy in space and the local
relations.** -/
theorem ideal_spaceRel (a : FoamObject n) (X Y : List WebStep) :
    ideal k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (spaceRel k n v) (eraseObject a) X Y =
      ideal k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (variantRel k n v) (eraseObject a)
        X Y := by
  rcases subsingleton_or_nontrivial k with _ | _
  · have := Module.subsingleton k (FoamCell k)
    exact Subsingleton.elim _ _
  refine le_antisymm (ideal_le_ideal (fun w x y ρ hρ hc => ?_) X Y)
    (ideal_le_ideal (fun w x y ρ hρ hc => ?_) X Y)
  · exact hρ.elim mem_ideal_of_isotopicRel fun h => mem_ideal_of_mem h.1 hc
  · by_cases hi : ρ ∈ isotopyRel k n (wordAct (webAct n) w (eraseObject a)) x y
    swap
    · exact mem_ideal_of_mem (.inr ⟨hρ, hi⟩) hc
    by_cases hx : wordAct (webAct n) x (wordAct (webAct n) w (eraseObject a)) = none
    · rw [← one_mul ρ]
      refine mul_mem_ideal_of_mem_cells (mem_ideal_of_mem (.inr ⟨?_, fun h => ?_⟩)
        (one_mem_cells _ _)) hc
      · cases v <;> simp [foamRel, bulletFoamRel, hx]
      · simpa using coeffSum_eq_zero h
    by_cases hxy : wordAct (webAct n) x (wordAct (webAct n) w (eraseObject a)) =
      wordAct (webAct n) y (wordAct (webAct n) w (eraseObject a))
    swap
    · rw [eq_zero_of_mem_cells_of_wordAct_ne hc hxy]
      exact zero_mem _
    obtain ⟨l, hl⟩ : ∃ l, wordAct (webAct n) w (eraseObject a) = some l :=
      Option.ne_none_iff_exists'.1 fun h => hx (by rw [h, wordAct_webAct_none])
    obtain ⟨l₀, hl₀⟩ : ∃ l₀, eraseObject a = some l₀ :=
      Option.ne_none_iff_exists'.1 fun h => by simp [h, wordAct_webAct_none] at hl
    obtain ⟨-, -, -, hl', -⟩ := web_cutWord (isLegal_of_eraseObject hl₀) (hl₀ ▸ hl)
    rw [hl] at hi hc hx hxy ⊢
    obtain ⟨l₁, hx₁⟩ := Option.ne_none_iff_exists'.1 hx
    have h₁ := web_cutWord hl' hx₁
    have h₂ := web_cutWord hl' (hxy.symm.trans hx₁)
    rcases isMove_of_isotopyRel hl' hx hi hc with rfl | ⟨D, E, hD, hDl, h, rfl⟩
    · exact zero_mem _
    have := h.sub_mem_ideal (k := k) v (openCuts_subset hl') hD h₁.2.1 hDl
    rwa [h₁.1, h₂.1, region_openCuts fun a ha => (hl' a ha).1] at this

section TwoCategory

open FoamTwoCategory

/-- **Two combinations of foams are the same 2-morphism exactly when they differ by isotopies in
space and local relations.** -/
theorem foam_eq_iff {a b : FoamTwoCategory k n v} {f g : a ⟶ b} {ρ σ : FoamCell k}
    (hρ : ρ ∈ cellsBetween f g) (hσ : σ ∈ cellsBetween f g) :
    foam f g ρ = foam f g σ ↔
      ρ - σ ∈ ideal k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (spaceRel k n v)
        (eraseObject (label a)) (word f) (word g) := by
  rw [foam_eq_foam_iff hρ hσ, ideal_spaceRel]

/-- **Every 2-morphism is a combination of foams in space.** -/
theorem span_foam_eq_top {a b : FoamTwoCategory k n v} (f g : a ⟶ b) :
    Submodule.span k {η : f ⟶ g | ∃ (ι : Type) (κ : ι → ℕ × ℕ × ℕ) (N : ℕ) (F : SpaceFoam ι)
      (m : FoamCell k), F.IsLeftDirected κ N ∧ HasLabelsLE N n F ∧
        IsReadAs κ N F (eraseObject (label a)) (word f) (word g) m ∧ η = foam f g m} = ⊤ := by
  refine (Submodule.eq_top_iff').2 fun η => ?_
  by_cases hf : wordAct (webAct n) (word f) (eraseObject (label a)) = none
  · rw [(isZero_of_wordAct hf).eq_of_src η 0]
    exact zero_mem _
  obtain ⟨ρ, hρ, rfl⟩ := exists_foam η
  induction hρ using Submodule.span_induction with
  | mem ρ hρ =>
    obtain ⟨d, hd, rfl⟩ := hρ
    obtain ⟨l', hl'⟩ := Option.ne_none_iff_exists'.1 hf
    obtain ⟨l, hl⟩ : ∃ l, eraseObject (label a) = some l :=
      Option.ne_none_iff_exists'.1 fun h => hf (by rw [h, wordAct_webAct_none])
    have hg := hd.wordAct_eq.symm.trans hl'
    have hleg := isLegal_of_eraseObject hl
    rw [hl] at hd hf hl' hg
    have hx := web_cutWord hleg hl'
    have hy := web_cutWord hleg hg
    obtain ⟨e, hp, ht⟩ := pictureCell_pictureOf (k := k) hleg hf hd
    obtain ⟨ι, _, κ, F, p, q, hF, hq, -, h, -⟩ :=
      areIsotopic_of_isPath hp (fit_of_isLayer ht) hx.2.1.colour
    refine Submodule.subset_span ⟨ι, κ, l.sum, F 0, _, hF.isLeftDirected 0,
      (h.hasLabelsLE_iff (hF.isLeftDirected 0)).2 ?_, ⟨_, _, _, h, ?_⟩, rfl⟩
    all_goals rw [hF.openRight_eq hq (openCuts_subset hleg)]
    exacts [⟨hx.2.1, ht⟩, ⟨by rw [hl, region_openCuts fun a ha => (hleg a ha).1], hx.1.symm,
      hy.1.symm, e.symm⟩]
  | zero => rw [foam_zero]; exact zero_mem _
  | add m m' hm hm' ih ih' => rw [foam_add hm hm']; exact add_mem ih ih'
  | smul c m hm ih => rw [foam_smul c hm]; exact Submodule.smul_mem _ c ih

end TwoCategory

end FoamCat.SpaceFoam
