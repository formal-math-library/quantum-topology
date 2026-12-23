/-
Foams between sl2 ladders with any surroundings are combinations of elementary foams.
-/
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.DrawnPieces
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.MirrorImages
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.MirrorSurroundings
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.Realisations

/-!
# The elementary foams suffice

A foam in space between the webs of two ladders that changes nothing outside a disc round them
evaluates like a combination of composites of elementary foams, for any labels of the uprights,
whatever lies outside and however the foam is closed off.

What the foam is in the disc is put into the surroundings where the ladders are over the mirror
image of the first one and closed up by circles. There closed values give the combination. The
entries of all foams in the disc change by one factor when the surroundings change.

* `FoamCat.Sl2.exists_mem_surfaceValues_of_isRealizedBy`: **the elementary foams suffice.**
-/

open PresentedBicategory GlFoam GlFoam.Brick FoamBetween FloerLinks.OneLine FoamCat
open Finsupp (single)
open MvPolynomial (X)

noncomputable section

namespace FoamCat.Sl2

set_option maxSynthPendingDepth 3

variable {m a : ℕ} {ℓ ℓ' : Labels m} {p q w : Rows m} {U : Set (ℝ × ℝ)}
  {H₀ H G₀ G O : ℤ × ℤ →₀ ℤ}

section Entries

variable {K : Type} [Field K] {φ : MvPolynomial (Fin 2) ℤ →+* K}
  {g : ∀ H : ℤ × ℤ →₀ ℤ, HeightFamily H 2 → RatFunInt 2} (hφ : φ (X 0) ≠ φ (X 1))
  (h0 : φ (X 0) + φ (X 1) = 0) (hg : IsGauge g) (hU : IsLadderDisc m p.length a U)
  (hpq : p.length = q.length) (hH : IsSurrounding ℓ p q a H₀ H) (hG : IsSurrounding ℓ p q a G₀ G)
include hφ h0 hg hU hpq hH hG

/-- **Two surroundings**: the entries of all combinations of elementary foams between the same
coloured ladders differ by the factor of the foams in the disc. -/
theorem IsSurrounding.cellEntry_eq {b₀ : HeightFamily H₀ 2} {b : HeightFamily H 2}
    {c₀ : HeightFamily G₀ 2} {c : HeightFamily G 2} (hb : IsOutside m p.length b₀.1 b.1)
    (hc : IsOutside m p.length c₀.1 c.1) {k : K}
    (hk : ∀ (P : LocalTerm 2) (W : FoamBetween (web H₀) (web H))
      (V : FoamBetween (web G₀) (web G)), P.IsRealizedBy U W → P.IsRealizedBy U V →
        foamEntry φ V c₀ c = k * foamEntry φ W b₀ b)
    {e : Cell m} {ψ} (he : (e, ψ) ∈ surfaceValues ℓ p q H₀ H) :
    cellEntry φ g e p q c₀ c = k * cellEntry φ g e p q b₀ b := by
  induction he using surfaceValues_induction with
  | drawn d n T hT =>
    obtain ⟨Q, hQ⟩ := Draws.exists_piece hU hpq hH hT
    obtain ⟨T₁, D₁, hT₁, hD₁, e₁⟩ := hQ H₀ H hH
    obtain ⟨T₂, D₂, hT₂, hD₂, e₂⟩ := hQ G₀ G hG
    rw [hT₁.cellEntry_eq hφ h0 hg e₁ hb, hT₂.cellEntry_eq hφ h0 hg e₂ hc, hk Q D₁ D₂ hD₁ hD₂]
    ring
  | zero => simp [cellEntry, Colouring.evaluation]
  | add e ψ e' ψ' _ _ h h' =>
    simp only [cellEntry, if_pos hb, if_pos hc, Colouring.evaluation, map_add, LinearMap.add_apply,
      Finsupp.add_apply] at h h' ⊢
    rw [mul_add, add_div, h, h']
    ring
  | smul r e ψ _ h =>
    simp only [cellEntry, if_pos hb, if_pos hc, Colouring.evaluation, map_zsmul,
      LinearMap.smul_apply, Finsupp.smul_apply, mul_smul_comm, smul_div_assoc] at h ⊢
    rw [h]

/-- **The entries of a foam in the disc** are those of a combination of elementary foams, if they
are so in the surroundings where the ladders are over the mirror image of the first one. -/
theorem IsSurrounding.foamEntry_eq_sum (hp : wordAct Rung.act p.reduceOption (some ℓ) = some ℓ')
    (hG₀ : Shows ℓ' (p ++ w) G₀) (hG' : Shows ℓ' (q ++ w) G)
    (hw : w.reduceOption = revWord p.reduceOption) (hO : IsClosedUp ℓ' O)
    (hfam : ∀ (o : HeightFamily O 2) (r : List (Colouring m)),
      r.head? = some (levelColouring m o.1 0) → r.getLast? = some (levelColouring m o.1 0) →
      (IsPath Colouring.fits Colouring.rungMove (some ℓ') (p ++ w).reduceOption r →
        ∃ b : HeightFamily G₀ 2, IsOutside m (p ++ w).length o.1 b.1 ∧
          rowPath b.1 (p ++ w) 0 = r) ∧
      (IsPath Colouring.fits Colouring.rungMove (some ℓ') (q ++ w).reduceOption r →
        ∃ b : HeightFamily G 2, IsOutside m (p ++ w).length o.1 b.1 ∧ rowPath b.1 (q ++ w) 0 = r))
    {n : ℕ} {e : Fin n → Cell m} {σ : Fin n → K}
    {ψ : Fin n → FoamBetween PlaneWeb.empty (web H₀) → FoamBetween (web H) PlaneWeb.empty →
      Polynomial ℤ} (he : ∀ i, (e i, ψ i) ∈ surfaceValues ℓ p q H₀ H) {S : LocalTerm 2}
    {W : FoamBetween (web H₀) (web H)} {V : FoamBetween (web G₀) (web G)} (hW : S.IsRealizedBy U W)
    (hV : S.IsRealizedBy U V)
    (hσ : ∀ (o : HeightFamily O 2) (c₀ : HeightFamily G₀ 2) (c : HeightFamily G 2),
      IsOutside m (p ++ w).length o.1 c₀.1 → IsOutside m p.length c₀.1 c.1 →
        (rowPath c₀.1 (p ++ w) 0).reverse = rowPath c₀.1 (p ++ w) 0 →
          foamEntry φ V c₀ c = ∑ i, σ i * cellEntry φ g (e i) p q c₀ c)
    (b₀ : HeightFamily H₀ 2) (b : HeightFamily H 2) :
    foamEntry φ W b₀ b = ∑ i, σ i * cellEntry φ g (e i) p q b₀ b := by
  have hφ' := injective_of_ne hφ
  by_cases hb : IsOutside m p.length b₀.1 b.1
  swap
  · have h : colourMatrix 2 W (familyColouring H₀ b₀.1) (familyColouring H b.1) = 0 := by
      by_contra h
      exact hb (hH.isStraight.isOutside hU hH.agree hW h)
    rw [foamEntry, h, Finset.sum_eq_zero fun i _ => by rw [cellEntry, if_neg hb, mul_zero]]
    simpa using specialValue_algebraMap φ 0
  -- the same coloured ladders over the mirror image
  have hs := isPath_rowPath hH.shows b₀
  have ht := isPath_rowPath hH.showsTop b
  obtain ⟨hs₁, hs₂⟩ := ends_rowPath hH.shows b₀
  obtain ⟨ht₁, ht₂⟩ := ends_rowPath hH.showsTop b
  have ht₁' := ht₁.trans (congrArg some hb.levelColouring_zero)
  have hst : (rowPath b.1 q 0).getLast? = (rowPath b₀.1 p 0).getLast? := by
    rw [hs₂, ht₂, ← hpq, levelColouring_congr fun x i => hb x i p.length (by omega)]
  have hR := isPath_append_reverse hp hs hs.1 rfl
  have hR' := isPath_append_reverse hp hs ht.1 hst
  rw [← hw, ← List.reduceOption_append] at hR hR'
  obtain ⟨A, x, hA⟩ := hs.1.exists_concat
  obtain ⟨A', x', hA'⟩ := ht.1.exists_concat
  obtain rfl : x' = x := by simpa [hA, hA'] using hst
  have htail : (rowPath b₀.1 p 0).reverse.tail = A.reverse := by simp [hA]
  have hlast : ∀ C : List (Colouring m), (C ++ [x'] ++ A.reverse).getLast? =
      some (levelColouring m b₀.1 0) := fun C => by
    have : C ++ [x'] ++ A.reverse = C ++ (rowPath b₀.1 p 0).reverse := by simp [hA]
    rw [this, List.getLast?_append_of_ne_nil _ (by simp [hA]), List.getLast?_reverse, hs₁]
  have hhead : ∀ {C D : List (Colouring m)} {c : Colouring m}, C.head? = some c →
      (C ++ D).head? = some c := fun h => by rw [List.head?_append, h]; rfl
  obtain ⟨o, ho⟩ := hO.exists_eq (levelColouring m b₀.1 0) (by
    obtain ⟨y, B, hB⟩ := hs.1.exists_cons
    obtain ⟨z, hz, hz'⟩ := hs.2
    rw [hB] at hs hz hs₁
    have := hs.1.ok_head Colouring.fits_step hz hz'
    rw [hp, Option.some_injective _ hs₁] at this
    exact (Option.some_injective _ this).symm)
  obtain ⟨c₀, hc₀, e₀⟩ := (hfam o _ (ho ▸ hhead hs₁) (by rw [ho, htail, hA]; exact hlast A)).1 hR
  obtain ⟨c, hc, e₁⟩ := (hfam o _ (ho ▸ hhead ht₁') (by rw [ho, htail, hA']; exact hlast A')).2 hR'
  rw [rowPath_append_tail hG₀] at e₀
  rw [rowPath_append_tail hG'] at e₁
  obtain ⟨h₀, h₀'⟩ := List.append_inj e₀ (by simp [length_rowPath])
  obtain ⟨h₁, h₁'⟩ := List.append_inj e₁ (by simp [length_rowPath])
  have hpath : rowPath c.1 w p.length = rowPath c₀.1 w p.length := by
    have e := rowPath_eq_cons hG' c
    rw [← hpq] at e h₁'
    rw [e, rowPath_eq_cons hG₀ c₀, h₀', h₁']
    refine congrArg (· :: _) (Option.some_injective _ ?_)
    rw [← (ends_rowPath hG.shows c₀).2, h₀, ← hst, ← h₁, (ends_rowPath hG.showsTop c).2, hpq]
  have hc' := isOutside_of_rowPath_eq hG₀ hG' hpq (hc₀.trans_symm hc) hpath
  obtain ⟨κ, hκ, hκ'⟩ := IsSurrounding.exists_ratio hU hpq hH hG hb hc' h₀ h₁
  have hk : ∀ (P : LocalTerm 2) (W : FoamBetween (web H₀) (web H))
      (V : FoamBetween (web G₀) (web G)), P.IsRealizedBy U W → P.IsRealizedBy U V →
        foamEntry φ V c₀ c = specialValue φ κ * foamEntry φ W b₀ b := fun P W V hW hV =>
    (congrArg (specialValue φ) (hκ' P W V hW hV)).trans
      (specialValue_mul (hκ φ hφ).1 (colourMatrix_mem_specialisable hφ' W _ _))
  refine mul_left_cancel₀ (hκ φ hφ).2 ?_
  rw [← hk S W V hW hV, hσ o c₀ c hc₀ hc' (by
    rw [rowPath_append_tail hG₀, h₀, h₀', htail, hA]
    simp), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [IsSurrounding.cellEntry_eq hφ h0 hg hU hpq hH hG hb hc' hk (he i)]
  ring

end Entries

/-- The image of the variable under an injective map to a field is transcendental. -/
theorem transcendental_of_injective {K : Type*} [Field K] {θ : Polynomial ℤ →+* K}
    (hθ : Function.Injective θ) : Transcendental ℤ (θ Polynomial.X) := by
  rintro ⟨f, hf, h⟩
  refine hf (hθ ?_)
  rw [map_zero, ← h]
  exact ((Polynomial.aeval_algHom_apply θ.toIntAlgHom Polynomial.X f).trans
    (congrArg θ (Polynomial.aeval_X_left_apply f))).symm

/-- A field with a variable and its negative. -/
theorem exists_opposite_variables : ∃ (K : Type) (_ : Field K) (θ : Polynomial ℤ →+* K)
    (φ : MvPolynomial (Fin 2) ℤ →+* K), Function.Injective θ ∧
      (∀ s : SymPoly 2 ℤ, φ s.1 = θ (oppositeValue s)) ∧ φ (X 0) + φ (X 1) = 0 ∧
        Transcendental ℤ (φ (X 0)) := by
  let θ : Polynomial ℤ →+* FractionRing (Polynomial ℤ) := algebraMap _ _
  have hθ : Function.Injective θ := IsFractionRing.injective _ _
  refine ⟨_, inferInstance, θ, θ.comp (MvPolynomial.aeval ![Polynomial.X, -Polynomial.X]).toRingHom,
    hθ, fun _ => rfl, by simp, ?_⟩
  simpa using transcendental_of_injective hθ

/-- Foams with the same colour matrix have the same values, however they are closed off. -/
theorem polynomialValue_eq_of_colourMatrix_eq {N : ℕ} {Γ Γ' : PlaneWeb} {W W' : FoamBetween Γ Γ'}
    (h : colourMatrix N W = colourMatrix N W') (A : FoamBetween PlaneWeb.empty Γ)
    (B : FoamBetween Γ' PlaneWeb.empty) :
    ((A.stack W).stack B).toDecoratedFoam.polynomialValue N ℤ =
      ((A.stack W').stack B).toDecoratedFoam.polynomialValue N ℤ := by
  refine FaithfulSMul.algebraMap_injective (SymPoly N ℤ) (RatFunInt N) ?_
  rw [algebraMap_polynomialValue_int, algebraMap_polynomialValue_int, colourVector_stack,
    colourVector_stack, h]

/-- **Foams that fit into all surroundings** evaluate like combinations of elementary foams. -/
theorem exists_mem_surfaceValues_of_forall {u v : List (Rung m)}
    (hu : wordAct Rung.act u (some ℓ) = some ℓ') (hv : wordAct Rung.act v (some ℓ) = some ℓ') :
    ∃ K : ℕ, ∀ (p q : Rows m) (a : ℕ) (U : Set (ℝ × ℝ)) (P : LocalTerm 2), p.reduceOption = u →
      q.reduceOption = v → p.length = q.length → K ≤ p.length → IsLadderDisc m p.length a U →
        (∀ G₀ G : ℤ × ℤ →₀ ℤ, IsSurrounding ℓ p q a G₀ G →
          ∃ V : FoamBetween (web G₀) (web G), P.IsRealizedBy U V) →
        ∃ c : Cell m, ∀ (H₀ H : ℤ × ℤ →₀ ℤ) (W : FoamBetween (web H₀) (web H)),
          IsSurrounding ℓ p q a H₀ H → P.IsRealizedBy U W → (c, fun A B =>
            oppositeValue (((A.stack W).stack B).toDecoratedFoam.polynomialValue 2 ℤ)) ∈
              surfaceValues ℓ p q H₀ H := by
  obtain ⟨n, e, c, h, he, hh, hrev, hc, hdual⟩ := exists_dual_foams hu hv
  choose N hN using fun i => exists_mem_surfaceValues_of_mem_foamCells (he i)
  obtain ⟨L, hL⟩ := exists_mem_surfaceValues_of_mem_foamCells hh
  choose L' hL' using fun i => exists_mem_surfaceValues_of_mem_foamCells (hc i)
  refine ⟨Finset.univ.sup N, ?_⟩
  rintro p q a U P rfl rfl hpq hl hU hP
  obtain ⟨w, G₀, G, O, hw, hn, hG, hG₀, hG', hO₀, hO₁, hO₂, hO, hfam⟩ :=
    exists_mirror hu hv hpq a (max L (Finset.univ.sup L'))
  obtain ⟨V, hV⟩ := hP G₀ G hG
  obtain ⟨K, _, θ, φ, hθ, hφθ, h0, hX⟩ := exists_opposite_variables
  obtain ⟨g, hg⟩ := exists_gauge 2
  have hφ : φ (X 0) ≠ φ (X 1) := fun h => zero_ne_one (injective_of_transcendental h0 hX h)
  have hx : dotVar φ false ≠ dotVar φ true := fun e => hφ (neg_injective e)
  have hx' : dotVar φ false + dotVar φ true = 0 := by
    rw [dotVar, dotVar, ← neg_add]
    exact neg_eq_zero.2 h0
  -- the surfaces over the mirror image
  have hr : (List.replicate (p ++ w).length (none : Option (Rung m))).reduceOption = [] := by simp
  have hl₁ : (p ++ w).length = (q ++ w).length := by simp [hpq]
  have hl₂ : w.length ≤ (p ++ w).length := by simp
  obtain ⟨ψ, hψ⟩ := hL _ (p ++ w) O G₀ hr (by rw [List.reduceOption_append, hw]) (by simp) (by
    rw [List.length_replicate]
    exact (le_max_left _ _).trans (hn.trans hl₂)) hO₀ hG₀ (by rwa [List.length_replicate])
  choose χ hχ using fun i => hL' i (q ++ w) _ G O (by rw [List.reduceOption_append, hw]) hr
    (by simp [hpq]) ((Finset.le_sup (f := L') (Finset.mem_univ i)).trans
      ((le_max_right _ _).trans (hn.trans (hl₂.trans hl₁.le)))) hG' hO₀
        (hl₁ ▸ fun i j hij => (hO₂ i j hij).symm)
  obtain ⟨σ, hσ⟩ := exists_coefficients hφθ h0 hX hg hO hr hO₀ hpq hG.shows hG.showsTop hG₀ hG'
    (by simp [hw, revWord]) (fun o t ht h₁ h₂ => (hfam o t h₁ h₂).1 ht) hψ hrev hχ (hdual hx hx')
    (V := V) fun b₀ b hb => hG.isStraight.isOutside hU hG.agree hV fun h => hb (by
      rw [foamEntry, h]
      simpa using specialValue_algebraMap φ 0)
  choose x hx using fun i => exists_mul_oppositeValue ℓ q.reduceOption (σ i)
  refine ⟨∑ i, e i * x i, fun H₀ H W hH hW => ?_⟩
  choose ψ hψ using fun i => hN i p q H₀ H rfl rfl hpq
    ((Finset.le_sup (f := N) (Finset.mem_univ i)).trans hl) hH.shows hH.showsTop hH.agree
  refine (congrArg (· ∈ surfaceValues ℓ p q H₀ H) ?_).mpr
    (Submodule.sum_mem _ fun i (_ : i ∈ Finset.univ) => hx i rfl (hψ i))
  refine Prod.ext (by simp only [Prod.fst_sum]) (funext fun A => funext fun B => hθ ?_)
  simp only [Prod.snd_sum, Finset.sum_apply]
  rw [← hφθ, map_value_eq_sum hφθ hφ h0 hg hψ (IsSurrounding.foamEntry_eq_sum hφ h0 hg hU hpq hH hG
    hu hG₀ hG' hw hO hfam hψ hW hV hσ)]
  simp only [map_sum, map_mul, hφθ]

/-- **The elementary foams suffice.** For any labels, a foam in space between the webs of two
ladders that changes nothing outside a disc round them evaluates like an integral combination of
composites of elementary foams, however it is closed off. The combination depends only on the
ladders and on what the foam is in the disc, not on the webs outside. The ladders are drawn with
enough rows. -/
theorem exists_mem_surfaceValues_of_isRealizedBy (ℓ : Labels m) (u v : List (Rung m)) :
    ∃ K : ℕ, ∀ (p q : Rows m) (a : ℕ) (U : Set (ℝ × ℝ)) (P : LocalTerm 2), p.reduceOption = u →
      q.reduceOption = v → p.length = q.length → K ≤ p.length → IsLadderDisc m p.length a U →
        ∃ c : PreCell ℤ (Rung m) (Gen m), ∀ (H₀ H : ℤ × ℤ →₀ ℤ) (W : FoamBetween (web H₀) (web H)),
          IsSurrounding ℓ p q a H₀ H → P.IsRealizedBy U W → (c, fun A B =>
            oppositeValue (((A.stack W).stack B).toDecoratedFoam.polynomialValue 2 ℤ)) ∈
              surfaceValues ℓ p q H₀ H := by
  by_cases hℓ : ∃ ℓ', wordAct Rung.act u (some ℓ) = some ℓ' ∧ wordAct Rung.act v (some ℓ) = some ℓ'
  swap
  · refine ⟨0, ?_⟩
    rintro p q a U P rfl rfl - - -
    refine ⟨0, fun H₀ H W h _ => (hℓ ?_).elim⟩
    obtain ⟨ℓ₁, h₁, e₁⟩ := h.shows.succ (Nat.zero_le _)
    obtain ⟨ℓ₂, h₂, e₂⟩ := h.showsTop.succ (Nat.zero_le _)
    obtain rfl : ℓ₁ = ℓ₂ := funext fun s => Fin.ext (by
      have h₁ := e₁ s
      have h₂ := e₂ s
      rw [h.agree _ _ (by simp), h.agree _ _ (by simp), h₁] at h₂
      omega)
    exact ⟨ℓ₁, h₁, h₂⟩
  obtain ⟨ℓ', hu, hv⟩ := hℓ
  obtain ⟨K, hK⟩ := exists_mem_surfaceValues_of_forall hu hv
  refine ⟨K, fun p q a U P hp hq hpq hl hU => ?_⟩
  -- the foam fits into all surroundings if it fits into one
  by_cases hP : ∃ (H₀ H : ℤ × ℤ →₀ ℤ) (W : FoamBetween (web H₀) (web H)),
    IsSurrounding ℓ p q a H₀ H ∧ P.IsRealizedBy U W
  swap
  · exact ⟨0, fun H₀ H W h h' => (hP ⟨H₀, H, W, h, h'⟩).elim⟩
  obtain ⟨H₁, H₂, W₁, hH₁, hW₁⟩ := hP
  obtain ⟨S, hS⟩ := IsSurrounding.exists_realisations hU hpq ℓ P
  obtain ⟨c, hc⟩ := hK p q a U S hp hq hpq hl hU (hS H₁ H₂ W₁ hH₁ hW₁).2
  refine ⟨c, fun H₀ H W hH hW => ?_⟩
  obtain ⟨W', hW', e⟩ := (hS H₀ H W hH hW).1
  convert hc H₀ H W' hH hW' using 5
  exact polynomialValue_eq_of_colourMatrix_eq e.symm _ _

end FoamCat.Sl2
