/-
A foam at one layer of a stage, seen through the equivalence of the stage.
-/
import Canon.Lemmas.FoamCategories.Comparison.StageChain
import Canon.Lemmas.FoamCategories.Comparison.StageSteps
import Canon.Lemmas.FoamCategories.Comparison.StageStrands
import Canon.Lemmas.FoamCategories.Comparison.WhiskerBimodules

/-!
# A foam at one layer of a stage

Between two tuples of states that differ at one layer a foam of that layer is whiskered by the
words of the other layers.  Seen through the equivalences of the stages it acts on a product of
polynomials in the marks and in the pieces as the foam does at the middle of its layer, and keeps
every other factor: those lie in the outer parts of the word.

* `FoamCat.SameOuterPlace`: places of two words that are one place of their common outer parts.
* `FoamCat.foamQuotMap_whisk_of_places`: a whiskered foam and factors at such places.
* `FoamCat.foamQuotMap_whisk_stage`: **the foam on the products of the pieces of a stage**.
* `FoamCat.foamQuotMap_whisk_stageStep`: **the same with the maps of a step of a stage**.
-/

noncomputable section

namespace FoamCat

open MvPolynomial PresentedBicategory SymModel Diagram.Layered

/-- Two places, in words with middles of lengths `x` and `x'` after a common part of length `p`,
that are one place of that part or one place of the common part after the middles. -/
def SameOuterPlace (p x x' : ℕ) (z z' : ℕ × ℕ) : Prop :=
  z.2 = z'.2 ∧ ((z.1 ≤ p ∧ z'.1 = z.1) ∨ ∃ r, z.1 = p + x + r ∧ z'.1 = p + x' + r)

/-- Substitutions of variables that agree modulo an ideal agree modulo it. -/
theorem rename_sub_rename_mem {R : Type} [CommRing R] {σ τ : Type} (I : Ideal (MvPolynomial τ R))
    {f g : σ → τ} (h : ∀ x, X (f x) - X (g x) ∈ I) (p : MvPolynomial σ R) :
    rename f p - rename g p ∈ I := by
  refine Ideal.Quotient.eq.1 ?_
  exact AlgHom.congr_fun (MvPolynomial.algHom_ext
    (f := (Ideal.Quotient.mkₐ R I).comp (rename f))
    (g := (Ideal.Quotient.mkₐ R I).comp (rename g))
    fun x => by simpa using Ideal.Quotient.eq.2 (h x)) p

/-- The module of an equal web renames the variables. -/
theorem MarkedWeb.spaceCast_single {k : Type} [CommRing k] {B : Type} {col : B → ℕ}
    {W W' : MarkedWeb B col} (e : W = W') (p : MvPolynomial W.Var k) :
    MarkedWeb.spaceCast (k := k) e (Finsupp.single ∅ p) ∅ =
      rename (fun a => cast (congrArg MarkedWeb.Var e) a) p := by
  subst e
  exact Finsupp.single_eq_same.trans (rename_id_apply p).symm

section Places

variable {M : ℕ} {k : Type} [Field k] {P W W' : List WebStep} {l l₁ m m₁ : List ℕ}

/-- Variables at one place of a part of two words are, up to marks, one variable of the part. -/
theorem exists_subwordVar_sub_mem (hP : wordAct (webAct M) P (some m) = some m₁)
    {hw : wordAct (webAct M) W (some l) = some l₁}
    {hw' : wordAct (webAct M) W' (some l) = some l₁} (hcol : ∀ b, endColour l l₁ b ≠ 0)
    {o o' : ℕ} (hs : IsSubwordAt M o P W m l) (hs' : IsSubwordAt M o' P W' m l)
    {a : (wordWeb hw).Var} {a' : (wordWeb hw').Var} (hval : (a.2 : ℕ) = a'.2)
    {g : WordSegment M W l l₁} {g' : WordSegment M W' l l₁}
    (hg : Relation.EqvGen (wordWeb hw).Straight a.1 g)
    (hg' : Relation.EqvGen (wordWeb hw').Straight a'.1 g') {r : ℕ} (hr : r ≤ P.length)
    (e₁ : (segmentPlace g).1 = o + r) (e₁' : (segmentPlace g').1 = o' + r)
    (e₂ : (segmentPlace g').2 = (segmentPlace g).2) :
    ∃ b : (wordWeb hP).Var,
      X a - X (subwordVar hs hP hw b) ∈ Ideal.span (Set.range ((wordWeb hw).rowRight k)) ∧
        X a' - X (subwordVar hs' hP hw' b) ∈
          Ideal.span (Set.range ((wordWeb hw').rowRight k)) := by
  have hlt : (segmentPlace g).2 < (regionLabels M P m r).length := by
    rw [← hs.labels r hr, ← e₁]
    exact (segmentPlace_lt hw g).2
  let s : WordSegment M P m m₁ :=
    Sum.inr ⟨⟨r, Nat.lt_succ_of_le hr⟩, ⟨(segmentPlace g).2, hlt⟩⟩
  have ht : Relation.EqvGen (wordWeb hw).Straight a.1 (subwordSegment (l₁ := l₁) hs hP s) :=
    .trans _ _ _ hg (eqvGen_of_segmentPlace_eq hw hcol (Prod.ext e₁ rfl))
  have ht' : Relation.EqvGen (wordWeb hw').Straight a'.1 (subwordSegment (l₁ := l₁) hs' hP s) :=
    .trans _ _ _ hg' (eqvGen_of_segmentPlace_eq hw' hcol (Prod.ext e₁' e₂))
  have hc : (wordWeb hP).colour s = (wordWeb hw).colour a.1 :=
    (segmentLabel_subwordSegment (l₁ := l₁) hs hP s).symm.trans
      (MarkedWeb.sub_mem_of_eqvGen (k := k) ht).1.symm
  exact ⟨⟨s, Fin.cast hc.symm a.2⟩, (MarkedWeb.sub_mem_of_eqvGen (k := k) ht).2 _ _ rfl,
    (MarkedWeb.sub_mem_of_eqvGen (k := k) ht').2 _ _ hval.symm⟩

variable [CharZero k] {U V Y Y' : List WebStep} {K : Type*} [Field K] [Algebra k K]
  {y : Fin M → K} {hy : AlgebraicIndependent k y}

/-- **A whiskered foam keeps the factors at places outside its middle.** -/
theorem foamQuotMap_whisk_of_places (hu : wordAct (webAct M) U (some m₁) = some l₁)
    (hY : wordAct (webAct M) Y (some m) = some m₁) (hY' : wordAct (webAct M) Y' (some m) = some m₁)
    (hv : wordAct (webAct M) V (some l) = some m) (hW : W = U ++ Y ++ V) (hW' : W' = U ++ Y' ++ V)
    {hw : wordAct (webAct M) W (some l) = some l₁}
    {hw' : wordAct (webAct M) W' (some l) = some l₁} (hcol : ∀ b, endColour l l₁ b ≠ 0)
    {o o' : ℕ} (ho : o = U.length) (ho' : o' = U.length) (hs : IsSubwordAt M o Y W m l)
    (hs' : IsSubwordAt M o' Y' W' m l) {hm : m.sum ≤ M} {hl : l.sum ≤ M} (N : ℕ) {ρ g : FoamCell k}
    {hρ : ρ ∈ cells k (webAct M) FoamGen.reg FoamGen.dom FoamGen.cod (some m) Y Y'}
    {hg : g ∈ cells k (webAct M) FoamGen.reg FoamGen.dom FoamGen.cod (some l) W W'}
    (hgρ : g = whisk k U V ρ) {S : Type} {σ : S → (wordWeb hw).Var} {σ' : S → (wordWeb hw').Var}
    (hσ : ∀ x, ((σ x).2 : ℕ) = (σ' x).2 ∧ ∃ t t',
      Relation.EqvGen (wordWeb hw).Straight (σ x).1 t ∧
      Relation.EqvGen (wordWeb hw').Straight (σ' x).1 t' ∧
      SameOuterPlace U.length Y.length Y'.length (segmentPlace t) (segmentPlace t'))
    {Q : MvPolynomial (wordWeb hY).Var k} {Q' : MvPolynomial (wordWeb hY').Var k}
    (e : foamQuotMap hY hY' hy hm N ρ hρ (bimoduleClass hY N Q) = bimoduleClass hY' N Q')
    (p : MvPolynomial S k) :
    foamQuotMap hw hw' hy hl N g hg
        (bimoduleClass hw N (rename σ p * rename (subwordVar hs hY hw) Q)) =
      bimoduleClass hw' N (rename σ' p * rename (subwordVar hs' hY' hw') Q') := by
  subst hW hW' ho ho' hgρ
  have key : ∀ x, ∃ a : OuterVar hu hv,
      X (σ x) - X (outerVar hu hY hv hw a) ∈ Ideal.span (Set.range ((wordWeb hw).rowRight k)) ∧
        X (σ' x) - X (outerVar hu hY' hv hw' a) ∈
          Ideal.span (Set.range ((wordWeb hw').rowRight k)) := by
    intro x
    obtain ⟨hval, t, t', ht, ht', e₂, ⟨hr, e₁⟩ | ⟨r, e₁, e₁'⟩⟩ := hσ x
    · obtain ⟨b, hb⟩ := exists_subwordVar_sub_mem (k := k) hu hcol (isSubwordAt_left hY hv)
        (isSubwordAt_left hY' hv) hval ht ht' hr (Nat.zero_add _).symm
        (e₁.trans (Nat.zero_add _).symm) e₂.symm
      exact ⟨.inr (.inl b), hb⟩
    · have hlt := (segmentPlace_lt hw t).1
      simp only [List.length_append] at hlt
      obtain ⟨b, hb⟩ := exists_subwordVar_sub_mem (k := k) hv hcol isSubwordAt_right
        isSubwordAt_right
        hval ht ht' (show r ≤ V.length by omega) e₁ e₁' e₂.symm
      exact ⟨.inr (.inr b), hb⟩
  choose μ hμ hμ' using key
  have hmove : ∀ {w : List WebStep} (h : wordAct (webAct M) w (some l) = some l₁)
      (f f' : S → (wordWeb h).Var) (B : MvPolynomial (wordWeb h).Var k),
      (∀ x, X (f x) - X (f' x) ∈ Ideal.span (Set.range ((wordWeb h).rowRight k))) →
        bimoduleClass h N (rename f p * B) = bimoduleClass h N (rename f' p * B) := by
    intro w h f f' B hf
    refine (Submodule.Quotient.eq _).2 ?_
    show rename f p * B - rename f' p * B ∈ Ideal.span (Set.range ((wordWeb h).rowRight k))
    rw [← sub_mul]
    exact Ideal.mul_mem_right _ _ (rename_sub_rename_mem _ hf p)
  rw [hmove hw σ (outerVar hu hY hv hw ∘ μ) _ hμ, hmove hw' σ' (outerVar hu hY' hv hw' ∘ μ) _ hμ',
    ← rename_rename, ← rename_rename]
  exact foamQuotMap_whisk hu hY hY' hv hw hw' N e (rename μ p)

end Places

variable {n M : ℕ} {u v : List (Option (Strand n))} {ls : List (TokenLayer n)}
  (h : IsTokenPath u ls v) (hL : 0 < ls.length) {τ τ' : StageStates ls}

section Words

variable {c : Fin ls.length} (he : ∀ i ≠ c, τ' i = τ i)
include he

/-- The words from beyond the layer that changes stay. -/
theorem wordsFrom_congr {r : ℕ} (hr : (c : ℕ) < r) : wordsFrom τ' r = wordsFrom τ r := by
  unfold wordsFrom
  congr 2
  refine List.ext_getElem (by simp) fun i h₁ _ => ?_
  simp only [List.getElem_drop, List.getElem_ofFn]
  rw [he]
  exact fun e => by
    have := congrArg Fin.val e
    simp only at this
    omega

/-- The words before the layer that changes stay. -/
theorem wordsBefore_congr : wordsBefore τ' c = wordsBefore τ c := by
  unfold wordsBefore
  congr 2
  refine List.ext_getElem (by simp) fun i h₁ _ => ?_
  simp only [List.getElem_take, List.getElem_ofFn]
  rw [he]
  exact fun e => by
    have := congrArg Fin.val e
    simp only [List.length_take] at this h₁
    omega

/-- Before the layer that changes lengths move by one amount. -/
theorem length_wordsFrom_add : ∀ {r : ℕ}, r ≤ c →
    (wordsFrom τ' r).length + (wordsFrom τ c).length =
      (wordsFrom τ r).length + (wordsFrom τ' c).length := by
  suffices key : ∀ d r : ℕ, r + d = c → (wordsFrom τ' r).length + (wordsFrom τ c).length =
      (wordsFrom τ r).length + (wordsFrom τ' c).length from
    fun {r} hr => key (c - r) r (by omega)
  intro d
  induction d with
  | zero =>
    intro r hr
    obtain rfl : r = c := by omega
    exact Nat.add_comm _ _
  | succ d ih =>
    intro r hr
    have hlt : r < ls.length := by omega
    have e : τ' ⟨r, hlt⟩ = τ ⟨r, hlt⟩ := he _ fun e => by
      have := congrArg Fin.val e
      simp only at this
      omega
    have h₁ : (wordsFrom τ r).length = (wordsFrom τ (r + 1)).length +
        (TokenLayer.word _ (τ ⟨r, hlt⟩)).length := length_wordsFrom τ ⟨r, hlt⟩
    have h₂ : (wordsFrom τ' r).length = (wordsFrom τ' (r + 1)).length +
        (TokenLayer.word _ (τ ⟨r, hlt⟩)).length := by
      rw [← e]
      exact length_wordsFrom τ' ⟨r, hlt⟩
    have := ih (r + 1) (by omega)
    omega

/-- A mark is at one outer place in the two words. -/
theorem sameOuterPlace_markPlace (x : StageMark u ls) :
    SameOuterPlace (layerOffset τ c) (TokenLayer.word _ (τ c)).length
      (TokenLayer.word _ (τ' c)).length (markPlace τ x) (markPlace τ' x) := by
  refine ⟨rfl, ?_⟩
  rcases Nat.lt_or_ge (c : ℕ) x.1 with hlt | hge
  · exact Or.inl ⟨length_wordsFrom_le τ hlt, congrArg List.length (wordsFrom_congr he hlt)⟩
  · have h₁ := length_wordsFrom_add he hge
    have h₂ := length_wordsFrom_le τ hge
    have h₃ := length_wordsFrom τ c
    have h₄ := length_wordsFrom τ' c
    rw [show layerOffset τ' c = layerOffset τ c from
      congrArg List.length (wordsFrom_congr he (Nat.lt_succ_self _))] at h₄
    refine Or.inr ⟨(wordsFrom τ x.1).length - (wordsFrom τ c).length, ?_, ?_⟩ <;>
      simp only [markPlace] <;> omega

/-- A place in another layer is at one outer place in the two words. -/
theorem sameOuterPlace_layer {i : Fin ls.length} (hi : i ≠ c) {z : ℕ × ℕ}
    (hz : z.1 ≤ (TokenLayer.word _ (τ i)).length) :
    SameOuterPlace (layerOffset τ c) (TokenLayer.word _ (τ c)).length
      (TokenLayer.word _ (τ' c)).length (layerOffset τ i + z.1, z.2)
      (layerOffset τ' i + z.1, z.2) := by
  refine ⟨rfl, ?_⟩
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with hlt | hgt
  · have h₁ := length_wordsFrom_add he (show (i : ℕ) + 1 ≤ c from hlt)
    have h₂ := length_wordsFrom_le τ (show (i : ℕ) + 1 ≤ c from hlt)
    have h₃ := length_wordsFrom τ c
    have h₄ := length_wordsFrom τ' c
    rw [show layerOffset τ' c = layerOffset τ c from
      congrArg List.length (wordsFrom_congr he (Nat.lt_succ_self _))] at h₄
    refine Or.inr ⟨(wordsFrom τ (i + 1)).length + z.1 - (wordsFrom τ c).length, ?_, ?_⟩ <;>
      simp only [layerOffset] at h₃ h₄ ⊢ <;> omega
  · have h₁ := length_wordsFrom τ i
    have h₂ := length_wordsFrom_le τ (show (c : ℕ) + 1 ≤ i from hgt)
    refine Or.inl ⟨?_, congrArg (· + z.1) (congrArg List.length
      (wordsFrom_congr he (show (c : ℕ) < i + 1 by omega)))⟩
    simp only [layerOffset] at h₁ ⊢
    omega

end Words

variable (hn : 0 < n) (hM : n ≤ M) (hτ : ∀ i, TokenLayer.Fitting _ (τ i))
  (hw : wordAct (webAct M) (stageWord ls τ) (some (u.map tokenLabel)) = some (v.map tokenLabel))

/-- The equivalence of a stage takes a segment of a piece to where that of its layer puts it. -/
theorem invMap_pieceSegment (i : Fin ls.length) (idx : TokenLayer.Index ls[(i : ℕ)])
    (s : Fin (TokenLayer.pieceEnds _ idx) ⊕ (TokenLayer.pieceWeb _ (τ i) idx).Inner) :
    Relation.EqvGen (wordWeb hw).Straight
      ((stageEquiv h hL τ hτ hn hM hw).invMap.seg (pieceSegment h hL τ hτ ⟨i, idx⟩ s))
      (subwordSegment (l₁ := v.map tokenLabel) (isSubwordAt_layer h τ hn hM hτ i)
        (wordAct_layer hn hM _ _ (hτ i))
        ((layerEquiv hn hM _ _ (hτ i)).invMap.seg (pieceSegment (isTokenPath_singleton _)
          Nat.one_pos (singleState _ (τ i)) (fitting_singleState _ (τ i) (hτ i))
          ⟨⟨0, Nat.one_pos⟩, idx⟩ s))) := by
  have := invMap_stageEquiv h hL τ hτ hn hM hw i (pieceSegment (isTokenPath_singleton _)
    Nat.one_pos (singleState _ (τ i)) (fitting_singleState _ (τ i) (hτ i))
    ⟨⟨0, Nat.one_pos⟩, idx⟩ s)
  rwa [layerSegment_pieceSegment] at this

/-- The equivalence of a stage takes a mark to its place. -/
theorem exists_invMap_markSegment (x : StageMark u ls) : ∃ t,
    Relation.EqvGen (wordWeb hw).Straight
      ((stageEquiv h hL τ hτ hn hM hw).invMap.seg (markSegment h hL τ hτ x)) t ∧
      segmentPlace t = markPlace τ x := by
  have key : ∀ (i : Fin ls.length)
      (b : StageEnd (TokenLayer.dom ls[(i : ℕ)]) (TokenLayer.cod ls[(i : ℕ)])), ∃ t,
      Relation.EqvGen (wordWeb hw).Straight ((stageEquiv h hL τ hτ hn hM hw).invMap.seg
          (markSegment h hL τ hτ (layerMark h i (layerEndPlace _ b)))) t ∧
        segmentPlace t = markPlace τ (layerMark h i (layerEndPlace _ b)) := by
    intro i b
    refine ⟨_, invMap_stageEquiv h hL τ hτ hn hM hw i (Sum.inl b), ?_⟩
    exact (congrArg (fun t => segmentPlace (subwordSegment (l₁ := v.map tokenLabel)
      (isSubwordAt_layer h τ hn hM hτ i) (wordAct_layer hn hM _ _ (hτ i)) t))
      ((layerEquiv hn hM _ _ (hτ i)).invMap.seg_inl b)).trans
        (segmentPlace_layerEnd h τ hτ hn hM i b)
  obtain ⟨⟨r, hr⟩, a⟩ := x
  rcases Nat.lt_or_ge r ls.length with hlt | hge
  · have ha : (a : ℕ) < (TokenLayer.dom ls[r]).length := by
      rw [← tokensAt_eq_dom h r hlt]
      exact a.isLt
    have := key ⟨r, hlt⟩ (.inl (Fin.cast (List.length_map tokenLabel).symm ⟨a, ha⟩))
    rwa [show layerMark h ⟨r, hlt⟩ (layerEndPlace _ (Sum.inl (Fin.cast
      (List.length_map tokenLabel).symm
      ⟨a, ha⟩))) = ⟨⟨r, hr⟩, a⟩ from stageMark_ext rfl rfl] at this
  · have hlast : ls.length - 1 < ls.length := by omega
    have ha : (a : ℕ) < (TokenLayer.cod ls[ls.length - 1]).length := by
      rw [← tokensAt_succ u ls _ hlast, show ls.length - 1 + 1 = r by omega]
      exact a.isLt
    have := key ⟨_, hlast⟩ (.inr (Fin.cast (List.length_map tokenLabel).symm ⟨a, ha⟩))
    rwa [show layerMark h ⟨_, hlast⟩ (layerEndPlace _ (Sum.inr (Fin.cast
      (List.length_map tokenLabel).symm ⟨a, ha⟩))) = ⟨⟨r, hr⟩, a⟩ from
        stageMark_ext (show ls.length - 1 + 1 = r by omega) rfl] at this

section Main

variable {c : Fin ls.length} (hτ' : ∀ i, TokenLayer.Fitting _ (τ' i))
  (hw' : wordAct (webAct M) (stageWord ls τ') (some (u.map tokenLabel)) = some (v.map tokenLabel))
  (he : ∀ i ≠ c, τ' i = τ i)

include he in
/-- A segment of a piece other than the middle of the changed layer has one outer place. -/
theorem exists_outerPlace_piece {x : StagePieceIndex ls} (hx : x ≠ ⟨c, .inr (.inr ())⟩)
    (e : TokenLayer.pieceWeb _ (τ x.1) x.2 = TokenLayer.pieceWeb _ (τ' x.1) x.2)
    (a : (TokenLayer.pieceWeb _ (τ x.1) x.2).Var) :
    (a.2 : ℕ) = (cast (congrArg MarkedWeb.Var e) a).2 ∧ ∃ t t',
      Relation.EqvGen (wordWeb hw).Straight
        ((stageEquiv h hL τ hτ hn hM hw).invMap.seg (pieceSegment h hL τ hτ x a.1)) t ∧
      Relation.EqvGen (wordWeb hw').Straight
        ((stageEquiv h hL τ' hτ' hn hM hw').invMap.seg
          (pieceSegment h hL τ' hτ' x (cast (congrArg MarkedWeb.Var e) a).1)) t' ∧
      SameOuterPlace (layerOffset τ c) (TokenLayer.word _ (τ c)).length
        (TokenLayer.word _ (τ' c)).length (segmentPlace t) (segmentPlace t') := by
  obtain ⟨i, idx⟩ := x
  have hval : ∀ {B : Type} {col : B → ℕ} {W W' : MarkedWeb B col} (e : W = W') (a : W.Var),
      (a.2 : ℕ) = (cast (congrArg MarkedWeb.Var e) a).2 := by
    rintro B col W _ rfl a
    rfl
  refine ⟨hval e a, ?_⟩
  obtain ⟨b | s, j⟩ := a
  · have hfst : ∀ {B : Type} {col : B → ℕ} {W W' : MarkedWeb B col} (e : W = W') (b : B)
        (j : Fin (W.colour (Sum.inl b))),
        (cast (congrArg MarkedWeb.Var e) (⟨Sum.inl b, j⟩ : W.Var)).1 = Sum.inl b := by
      rintro B col W _ rfl b j
      rfl
    obtain ⟨t, ht, et⟩ := exists_invMap_markSegment h hL hn hM hτ hw
      (layerMark h i (TokenLayer.pieceEnd _ idx b))
    obtain ⟨t', ht', et'⟩ := exists_invMap_markSegment h hL hn hM hτ' hw'
      (layerMark h i (TokenLayer.pieceEnd _ idx b))
    refine ⟨t, t', ht, ?_, et ▸ et' ▸ sameOuterPlace_markPlace he _⟩
    rw [hfst e b j]
    exact ht'
  · by_cases hi : i = c
    · subst hi
      rcases idx with a | a | ⟨⟩
      · exact (s : Empty).elim
      · exact (s : Empty).elim
      · exact absurd rfl hx
    · refine ⟨_, _, invMap_pieceSegment h hL hn hM hτ hw i idx _,
        invMap_pieceSegment h hL hn hM hτ' hw' i idx _, ?_⟩
      have key : ∀ {l : TokenLayer n} {t t' : TokenLayer.State l}, t' = t →
          ∀ (ht : TokenLayer.Fitting l t) (ht' : TokenLayer.Fitting l t') (idx : TokenLayer.Index l)
            (e : TokenLayer.pieceWeb l t idx = TokenLayer.pieceWeb l t' idx)
            (a : (TokenLayer.pieceWeb l t idx).Var),
            segmentPlace ((layerEquiv hn hM l t' ht').invMap.seg (pieceSegment
              (isTokenPath_singleton l) Nat.one_pos (singleState l t')
              (fitting_singleState l t' ht') ⟨⟨0, Nat.one_pos⟩, idx⟩
              (cast (congrArg MarkedWeb.Var e) a).1)) =
            segmentPlace ((layerEquiv hn hM l t ht).invMap.seg (pieceSegment
              (isTokenPath_singleton l) Nat.one_pos (singleState l t)
              (fitting_singleState l t ht) ⟨⟨0, Nat.one_pos⟩, idx⟩ a.1)) := by
        rintro l t _ rfl ht ht' idx e a
        rfl
      have e' := key (he i hi) (hτ i) (hτ' i) idx e ⟨Sum.inr s, j⟩
      simp only [segmentPlace, subwordSegment, Sum.elim_inr] at e' ⊢
      rw [e']
      exact sameOuterPlace_layer he hi (Nat.le_of_lt_succ
        (segmentPlace_lt (wordAct_layer hn hM _ _ (hτ i)) _).1)

variable {k : Type} [Field k] [CharZero k]

/-- The polynomials of a piece of a layer in those of the word of the layer. -/
def layerPieceHom (l : TokenLayer n) (t : TokenLayer.State l) (ht : TokenLayer.Fitting l t)
    (idx : TokenLayer.Index l) :
    MvPolynomial (TokenLayer.pieceWeb l t idx).Var k →ₐ[k]
      MvPolynomial (wordWeb (wordAct_layer hn hM l t ht)).Var k :=
  ((layerEquiv hn hM l t ht).invMap.polyMap k).comp (MarkedWeb.renameHom k
    (pieceSegment (isTokenPath_singleton l) Nat.one_pos (singleState l t)
      (fitting_singleState l t ht) ⟨⟨0, Nat.one_pos⟩, idx⟩)
    (colour_pieceSegment (isTokenPath_singleton l) Nat.one_pos (singleState l t)
      (fitting_singleState l t ht) ⟨⟨0, Nat.one_pos⟩, idx⟩))

/-- The variables of the middle in the word of its layer. -/
theorem bimoduleClass_invMap_pieceSegment (N : ℕ) (i : Fin ls.length)
    (idx : TokenLayer.Index ls[(i : ℕ)])
    (B : MvPolynomial (wordWeb hw).Var k)
    (P : MvPolynomial (TokenLayer.pieceWeb _ (τ i) idx).Var k) :
    bimoduleClass hw N (B * (stageEquiv h hL τ hτ hn hM hw).invMap.polyMap k
        (MarkedWeb.renameHom k (pieceSegment h hL τ hτ ⟨i, idx⟩)
          (colour_pieceSegment h hL τ hτ ⟨i, idx⟩) P)) =
      bimoduleClass hw N (B * rename (subwordVar (isSubwordAt_layer h τ hn hM hτ i)
          (wordAct_layer hn hM _ _ (hτ i)) hw) (layerPieceHom hn hM _ _ (hτ i) idx P)) := by
  refine (Submodule.Quotient.eq _).2 ?_
  show B * _ - B * _ ∈ Ideal.span (Set.range ((wordWeb hw).rowRight k))
  rw [← mul_sub]
  refine Ideal.mul_mem_left _ _ ?_
  simp only [layerPieceHom, AlgHom.comp_apply, MarkedWeb.SegmentMap.polyMap, MarkedWeb.renameHom,
    rename_rename]
  refine rename_sub_rename_mem _ (fun a => ?_) P
  exact (MarkedWeb.sub_mem_of_eqvGen (k := k)
    (invMap_pieceSegment h hL hn hM hτ hw i idx a.1)).2 _ _ rfl

variable {K : Type*} [Field K] [Algebra k K] {y : Fin M → K} {hy : AlgebraicIndependent k y}

include he in
/-- **A foam at one layer of a stage acts on the middle of that layer.**  If through the
equivalences of the layer it takes the classes of the middle by a map of its pieces, then on a
product over the marks and the pieces of the stage it is that map and the identity elsewhere. -/
theorem foamQuotMap_whisk_stage (N : ℕ) {ρ g : FoamCell k}
    {hm : ((TokenLayer.dom ls[(c : ℕ)]).map tokenLabel).sum ≤ M}
    {hl : (u.map tokenLabel).sum ≤ M}
    {hρ : ρ ∈ cells k (webAct M) FoamGen.reg FoamGen.dom FoamGen.cod
      (some ((TokenLayer.dom ls[(c : ℕ)]).map tokenLabel)) (TokenLayer.word _ (τ c))
      (TokenLayer.word _ (τ' c))}
    {hg : g ∈ cells k (webAct M) FoamGen.reg FoamGen.dom FoamGen.cod (some (u.map tokenLabel))
      (stageWord ls τ) (stageWord ls τ')}
    (hgρ : g = whisk k (wordsFrom τ (c + 1)) (wordsBefore τ c) ρ)
    (F : ∀ x : StagePieceIndex ls, (TokenLayer.pieceWeb _ (τ x.1) x.2).Space k →ₗ[k]
      (TokenLayer.pieceWeb _ (τ' x.1) x.2).Space k)
    (hF : ∀ x ≠ ⟨c, .inr (.inr ())⟩,
      ∃ e : TokenLayer.pieceWeb _ (τ x.1) x.2 = TokenLayer.pieceWeb _ (τ' x.1) x.2,
        F x = MarkedWeb.spaceCast e)
    (hc : ∀ P, foamQuotMap (wordAct_layer hn hM _ _ (hτ c)) (wordAct_layer hn hM _ _ (hτ' c))
        hy hm N ρ hρ (bimoduleClass _ N (layerPieceHom hn hM _ _ (hτ c) (.inr (.inr ())) P)) =
      bimoduleClass _ N (layerPieceHom hn hM _ _ (hτ' c) (.inr (.inr ()))
        (F ⟨c, .inr (.inr ())⟩ (Finsupp.single ∅ P) ∅)))
    (q : MvPolynomial (Σ p, Fin (Sum.elim (endColour (u.map tokenLabel) (v.map tokenLabel))
      (innerColour u ls) p)) k)
    (p : ∀ j, MvPolynomial (stagePieces ls τ j).Var k) :
    foamQuotMap hw hw' hy hl N g hg
        (bimoduleClass hw N ((stageEquiv h hL τ hτ hn hM hw).invMap.polyMap k
          ((isGluing_stagePieces h hL τ hτ).markHom k q *
            ∏ j, (isGluing_stagePieces h hL τ hτ).pieceHom k j (p j)))) =
      bimoduleClass hw' N ((stageEquiv h hL τ' hτ' hn hM hw').invMap.polyMap k
        ((isGluing_stagePieces h hL τ' hτ').markHom k q *
          ∏ j, (isGluing_stagePieces h hL τ' hτ').pieceHom k j
            (F (stagePieceEquiv ls j) (Finsupp.single ∅ (p j)) ∅))) := by
  classical
  let G := isGluing_stagePieces h hL τ hτ
  let G' := isGluing_stagePieces h hL τ' hτ'
  let E := stageEquiv h hL τ hτ hn hM hw
  let E' := stageEquiv h hL τ' hτ' hn hM hw'
  let i₀ := middlePiece c
  have hi₀ : stagePieceEquiv ls i₀ = ⟨c, .inr (.inr ())⟩ := Equiv.apply_symm_apply _ _
  have hne : ∀ j : {j // j ≠ i₀}, stagePieceEquiv ls j ≠ ⟨c, .inr (.inr ())⟩ := fun j e =>
    j.2 ((stagePieceEquiv ls).injective (e.trans hi₀.symm))
  choose eW hW using fun j : {j // j ≠ i₀} => hF _ (hne j)
  let S := (Σ p, Fin (Sum.elim (endColour (u.map tokenLabel) (v.map tokenLabel))
    (innerColour u ls) p)) ⊕ Σ j : {j // j ≠ i₀}, (stagePieces ls τ j).Var
  let pv := fun (j : Fin (pieceCount ls)) (a : (stagePieces ls τ j).Var) =>
    (⟨glueSegment (stagePieces ls τ) (stageMarks h hL) j a.1,
      Fin.cast (G.colour_glueSegment j a.1).symm a.2⟩ : G.web.Var)
  let pv' := fun (j : Fin (pieceCount ls)) (a : (stagePieces ls τ' j).Var) =>
    (⟨glueSegment (stagePieces ls τ') (stageMarks h hL) j a.1,
      Fin.cast (G'.colour_glueSegment j a.1).symm a.2⟩ : G'.web.Var)
  let σ : S → (wordWeb hw).Var := fun x => E.invMap.varMap
    (Sum.elim G.markVar (fun x => pv x.1 x.2) x)
  let σ' : S → (wordWeb hw').Var := fun x => E'.invMap.varMap
    (Sum.elim G'.markVar (fun x => pv' x.1 (cast (congrArg MarkedWeb.Var (eW x.1)) x.2)) x)
  have hσ : ∀ x, ((σ x).2 : ℕ) = (σ' x).2 ∧ ∃ t t',
      Relation.EqvGen (wordWeb hw).Straight (σ x).1 t ∧
      Relation.EqvGen (wordWeb hw').Straight (σ' x).1 t' ∧
      SameOuterPlace (layerOffset τ c) (TokenLayer.word _ (τ c)).length
        (TokenLayer.word _ (τ' c)).length (segmentPlace t) (segmentPlace t') := by
    rintro (⟨z, i⟩ | ⟨j, a⟩)
    · have hz : markEquiv h hL ((markEquiv h hL).symm z) = z := Equiv.apply_symm_apply _ _
      obtain ⟨t, ht, et⟩ := exists_invMap_markSegment h hL hn hM hτ hw ((markEquiv h hL).symm z)
      obtain ⟨t', ht', et'⟩ := exists_invMap_markSegment h hL hn hM hτ' hw'
        ((markEquiv h hL).symm z)
      rw [markSegment, hz] at ht ht'
      exact ⟨rfl, t, t', ht, ht', et ▸ et' ▸ sameOuterPlace_markPlace he _⟩
    · obtain ⟨hv, t, t', ht, ht', hp⟩ :=
        exists_outerPlace_piece h hL hn hM hτ hw hτ' hw' he (hne j) (eW j) a
      refine ⟨hv, t, t', ?_, ?_, hp⟩
      · rw [pieceSegment_stagePieceEquiv] at ht
        exact ht
      · rw [pieceSegment_stagePieceEquiv] at ht'
        exact ht'
  let r : MvPolynomial S k := rename Sum.inl q *
    ∏ j : {j // j ≠ i₀}, rename (fun a => (Sum.inr ⟨j, a⟩ : S)) (p j)
  have hsplit : ∀ f : Fin (pieceCount ls) → MvPolynomial G.web.Var k,
      ∏ j, f j = (∏ j : {j // j ≠ i₀}, f j) * f i₀ := fun f => by
    rw [Fintype.prod_eq_mul_prod_subtype_ne f i₀, mul_comm]
  have hr : rename σ r = E.invMap.polyMap k (G.markHom k q *
      ∏ j : {j // j ≠ i₀}, G.pieceHom k j (p j)) := by
    simp only [r, map_mul, map_prod, rename_rename, MarkedWeb.SegmentMap.polyMap,
      MarkedWeb.renameHom, IsGluing.markHom, IsGluing.pieceHom]
    rfl
  have hr' : rename σ' r = E'.invMap.polyMap k (G'.markHom k q * ∏ j : {j // j ≠ i₀},
      G'.pieceHom k j (F (stagePieceEquiv ls j) (Finsupp.single ∅ (p j)) ∅)) := by
    have e : ∀ j : {j // j ≠ i₀}, F (stagePieceEquiv ls j) (Finsupp.single ∅ (p j)) ∅ =
        rename (fun a => cast (congrArg MarkedWeb.Var (eW j)) a) (p j) := fun j => by
      rw [hW]
      exact MarkedWeb.spaceCast_single (eW j) (p j)
    simp only [e, r, map_mul, map_prod, rename_rename, MarkedWeb.SegmentMap.polyMap,
      MarkedWeb.renameHom, IsGluing.markHom, IsGluing.pieceHom]
    rfl
  have hu : wordAct (webAct M) (wordsFrom τ (c + 1))
      (some ((TokenLayer.cod ls[(c : ℕ)]).map tokenLabel)) = some (v.map tokenLabel) := by
    have := hw
    rwa [stageWord_eq_append τ c, wordAct_append, wordAct_append,
      wordAct_wordsBefore hn hM h τ hτ c c.isLt.le, tokensAt_eq_dom h c c.isLt,
      wordAct_layer hn hM _ _ (hτ c)] at this
  have hv : wordAct (webAct M) (wordsBefore τ c) (some (u.map tokenLabel)) =
      some ((TokenLayer.dom ls[(c : ℕ)]).map tokenLabel) := by
    rw [wordAct_wordsBefore hn hM h τ hτ c c.isLt.le, tokensAt_eq_dom h c c.isLt]
  have hW' : stageWord ls τ' =
      wordsFrom τ (c + 1) ++ TokenLayer.word _ (τ' c) ++ wordsBefore τ c := by
    rw [stageWord_eq_append τ' c, wordsFrom_congr he (Nat.lt_succ_self _), wordsBefore_congr he]
  have hmid : ∀ i idx, (⟨i, idx⟩ : StagePieceIndex ls) = ⟨c, .inr (.inr ())⟩ →
      ∀ P : MvPolynomial (TokenLayer.pieceWeb _ (τ i) idx).Var k,
      foamQuotMap hw hw' hy hl N g hg (bimoduleClass hw N (rename σ r *
          E.invMap.polyMap k (MarkedWeb.renameHom k (pieceSegment h hL τ hτ ⟨i, idx⟩)
            (colour_pieceSegment h hL τ hτ ⟨i, idx⟩) P))) =
        bimoduleClass hw' N (rename σ' r * E'.invMap.polyMap k (MarkedWeb.renameHom k
          (pieceSegment h hL τ' hτ' ⟨i, idx⟩) (colour_pieceSegment h hL τ' hτ' ⟨i, idx⟩)
          (F ⟨i, idx⟩ (Finsupp.single ∅ P) ∅))) := by
    intro i idx hx
    obtain ⟨hi, hidx⟩ := Sigma.mk.inj_iff.1 hx
    subst i
    obtain rfl := eq_of_heq hidx
    intro P
    rw [bimoduleClass_invMap_pieceSegment, bimoduleClass_invMap_pieceSegment]
    have key := foamQuotMap_whisk_of_places (hw := hw) (hw' := hw') (hy := hy) (hl := hl)
      (hg := hg) hu (wordAct_layer hn hM _ _ (hτ c))
      (wordAct_layer hn hM _ _ (hτ' c)) hv (stageWord_eq_append τ c) hW'
      (endColour_tokenLabel_ne_zero hn u v) rfl
      (congrArg List.length (wordsFrom_congr he (Nat.lt_succ_self _)))
      (isSubwordAt_layer h τ hn hM hτ c) (isSubwordAt_layer h τ' hn hM hτ' c) N hgρ hσ (hc P) r
    exact key
  have hlast := hmid (stagePieceEquiv ls i₀).1 (stagePieceEquiv ls i₀).2 hi₀ (p i₀)
  rw [hr, hr', ← map_mul, ← map_mul] at hlast
  have hP : ∀ (τ : StageStates ls) (hτ : ∀ i, TokenLayer.Fitting _ (τ i))
      (P : MvPolynomial (stagePieces ls τ i₀).Var k),
      MarkedWeb.renameHom k (pieceSegment h hL τ hτ (stagePieceEquiv ls i₀))
          (colour_pieceSegment h hL τ hτ (stagePieceEquiv ls i₀)) P =
        (isGluing_stagePieces h hL τ hτ).pieceHom k i₀ P := by
    intro τ hτ P
    refine congrArg (fun f => rename f P) (funext fun a => ?_)
    have e := congrFun (pieceSegment_stagePieceEquiv h hL τ hτ i₀) a.1
    exact Sigma.ext e ((Fin.heq_ext_iff (congrArg (stageWeb h hL τ hτ).colour e)).2 rfl)
  rw [hP, hP, mul_assoc, mul_assoc] at hlast
  rw [hsplit, Fintype.prod_eq_mul_prod_subtype_ne _ i₀, mul_comm (IsGluing.pieceHom _ _ i₀ _)]
  exact hlast

include he in
/-- **A foam that acts on the middle of a layer as a step acts on a stage as that step.** -/
theorem foamQuotMap_whisk_stageStep (N : ℕ) {ρ g : FoamCell k}
    {hm : ((TokenLayer.dom ls[(c : ℕ)]).map tokenLabel).sum ≤ M}
    {hl : (u.map tokenLabel).sum ≤ M}
    {hρ : ρ ∈ cells k (webAct M) FoamGen.reg FoamGen.dom FoamGen.cod
      (some ((TokenLayer.dom ls[(c : ℕ)]).map tokenLabel)) (TokenLayer.word _ (τ c))
      (TokenLayer.word _ (τ' c))}
    {hg : g ∈ cells k (webAct M) FoamGen.reg FoamGen.dom FoamGen.cod (some (u.map tokenLabel))
      (stageWord ls τ) (stageWord ls τ')}
    (hgρ : g = whisk k (wordsFrom τ (c + 1)) (wordsBefore τ c) ρ)
    (χ : ∀ a b (_positive : Bool) (t t' : CrossingState a b),
      (crossingWeb a b t).Space k →ₗ[k] (crossingWeb a b t').Space k)
    (hc : ∀ P, foamQuotMap (wordAct_layer hn hM _ _ (hτ c)) (wordAct_layer hn hM _ _ (hτ' c))
        hy hm N ρ hρ (bimoduleClass _ N (layerPieceHom hn hM _ _ (hτ c) (.inr (.inr ())) P)) =
      bimoduleClass _ N (layerPieceHom hn hM _ _ (hτ' c) (.inr (.inr ()))
        (TokenLayer.pieceStep χ _ (τ c) (τ' c) (.inr (.inr ())) (Finsupp.single ∅ P) ∅)))
    (q : MvPolynomial (Σ p, Fin (Sum.elim (endColour (u.map tokenLabel) (v.map tokenLabel))
      (innerColour u ls) p)) k)
    (p : ∀ j, MvPolynomial (stagePieces ls τ j).Var k) :
    foamQuotMap hw hw' hy hl N g hg
        (bimoduleClass hw N ((stageEquiv h hL τ hτ hn hM hw).invMap.polyMap k
          ((isGluing_stagePieces h hL τ hτ).markHom k q *
            ∏ j, (isGluing_stagePieces h hL τ hτ).pieceHom k j (p j)))) =
      bimoduleClass hw' N ((stageEquiv h hL τ' hτ' hn hM hw').invMap.polyMap k
        ((isGluing_stagePieces h hL τ' hτ').markHom k q *
          ∏ j, (isGluing_stagePieces h hL τ' hτ').pieceHom k j
            (stageStep χ he j (Finsupp.single ∅ (p j)) ∅))) := by
  classical
  refine foamQuotMap_whisk_stage h hL hn hM hτ hw hτ' hw' he N (hm := hm) (hρ := hρ) hgρ (fun x =>
    if hx : x.1 = c then TokenLayer.pieceStep χ _ (τ x.1) (τ' x.1) x.2
    else MarkedWeb.spaceCast (congrArg (fun t => TokenLayer.pieceWeb _ t x.2) (he _ hx).symm))
    (fun x hx => ?_) (fun P => ?_) q p
  · by_cases hi : x.1 = c
    · obtain ⟨e, he'⟩ := TokenLayer.pieceStep_eq_spaceCast χ _ (τ x.1) (τ' x.1) x.2 fun e =>
        hx (by obtain ⟨i, idx⟩ := x; cases hi; exact congrArg _ e)
      exact ⟨e, by rw [dif_pos hi, he']⟩
    · exact ⟨_, dif_neg hi⟩
  · rw [dif_pos rfl]
    exact hc P

omit [CharZero k] in
/-- The middle of a crossing layer read among the strands of the layer. -/
theorem layerPieceHom_cross {p q : List (Option (Strand n))} {x y : Strand n} {over : Bool}
    (t : TokenLayer.State ((p, Piece.cross x y over, q) : TokenLayer n))
    (ht : TokenLayer.Fitting _ t)
    (P : MvPolynomial (crossingWeb y.colour x.colour t).Var k) :
    layerPieceHom hn hM _ t ht (.inr (.inr ())) P =
      (layerEquiv hn hM _ t ht).invMap.polyMap k
        ((stageStrandReading (isTokenPath_singleton _) (singleState _ t)
          (fitting_singleState _ t ht)).coreHom k P) := by
  refine congrArg (fun R => (layerEquiv hn hM _ t ht).invMap.polyMap k R) ?_
  refine congrArg (fun f => rename f P) (funext fun a => ?_)
  have e := congrFun (core_stageStrandReading (isTokenPath_singleton _) (singleState _ t)
    (fitting_singleState _ t ht)) a.1
  exact (Sigma.ext e ((Fin.heq_ext_iff (congrArg (MarkedWeb.colour _) e)).2 rfl)).symm

end Main

end FoamCat

end
