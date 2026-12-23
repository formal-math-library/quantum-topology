/-
The numbers of a twisted space whose necks are traded.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.PlugTrade
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.SeparatedSheets
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.SplitNecks

/-!
# Numbers of traded necks

Necks of higher genus in a twisted space are replaced by coverings in which the sheets are separate.
Copies of the surface in the necks become copies of the surfaces of genus two in the sheets.

## Main results

* `FurtherProofs.PropertyP.IsFamilyTrade.exists_neckForm_eq`
-/

open scoped Manifold ContDiff Quaternion
open Set Function Manifold TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

open SurfaceNeck

variable {n : Counting} (hn : IsInvariant n) (hv : VanishesOnTori n) {K : SurfaceNeck}
  {B : BandedSurface} {k : ℕ} [NeZero k] {G : B.piece isPlaneFun_one k → K.piece} {v : K → ℂ}
  (hK : K.IsModel B G v) {U : ℂ → ℂ} {hU : IsPlug U}
  {c : Fin k → B.neck.piece → B.piece hU.isPlaneFun k} (hc : B.IsSheets hU c)

include hn hv hK

/-- **Copies of the surface in a late neck** are copies of the surfaces in the sheets. -/
theorem BandedSurface.IsSheets.number_eq {X : TwistedSpace} (hX : X.IsConnected)
    {e : K.piece → B.piece hU.isPlaneFun k} (he : B.IsLateNeck v e)
    {κ : B.piece hU.isPlaneFun k → X.toPiece} (hκ : Piece.IsPart κ) (hk : Piece.IsPart (κ ∘ e))
    {l : List (Place X.toPiece)} (hl : IsSeparated l) (hlκ : ∀ p ∈ l, Disjoint p.zeros (range κ))
    (m : ℕ) : (n X (K.places hk m ++ l) : ℂ) =
      neckForm (fun s => hκ.comp (hc.isPart s)) l n ((∑ s, MvPolynomial.X s) ^ m) := by
  obtain ⟨F, hF⟩ := BandedSurface.exists_angle hU k hκ
  choose E hE using BandedSurface.exists_isNeckAngle hc hκ
  have hlS : ∀ p ∈ l, Disjoint p.zeros ((B.slab hU k).map hκ).region := fun p hp =>
    (hlκ p hp).mono_right (image_subset_range _ _)
  rw [he.number_places hn hv hX hK hκ hk hF hl hlκ m, ← insertionForm_sum_pow hn hX hl
    (fun p hp x hx hxS => (disjoint_left.1 (hlS p hp) hx hxS).elim)
    (BandedSurface.isHomotopic_prod hc hκ hE hF),
    insertionForm_eq_neckForm hn hX hE (fun i j hij => ?_) hl hlS]
  show Disjoint (range (κ ∘ c i)) (range (κ ∘ c j))
  rw [range_comp, range_comp]
  exact (disjoint_image_iff hκ.injective).2 (hc.disjoint hij)

/-- **The numbers of both spaces**: copies of the surface in the old necks become copies of the
surfaces in the sheets of the new ones. -/
theorem IsFamilyTrade.exists_neckForm_eq {f : B.piece isPlaneFun_one k → B.piece hU.isPlaneFun k}
    (hf : ∀ x, 4 < |B.time isPlaneFun_one k x| →
      (B.base hU.isPlaneFun k (f x)).proj = (B.base isPlaneFun_one k x).proj ∧
      (B.base hU.isPlaneFun k (f x)).root = (B.base isPlaneFun_one k x).root)
    {F : Fin 4 → (y : B.piece hU.isPlaneFun k) → TangentSpace (𝓡 4) y}
    {hF : IsLocalFrameOn (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞ F univ} {hFt : IsTwist F pairTwist}
    {w : B.piece hU.isPlaneFun k → ℍ[ℝ]} {X X' : TwistedSpace} (hX : X.IsConnected)
    (hX' : X'.IsConnected) {J : Type} [Fintype J] {κ : J → K.piece → X.toPiece}
    (hκ : ∀ j, Piece.IsPart (κ j)) (hκd : Pairwise (Disjoint on fun j => range (κ j)))
    {e' : J → B.piece hU.isPlaneFun k → X'.toPiece} {W : Opens X.toPiece}
    {hW : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ W, g • x ∈ W} {ι : X.toPiece.restrict W hW → X'.toPiece}
    (hfar : Piece.IsFar (B.time isPlaneFun_one k) (B.time hU.isPlaneFun k) f)
    (h : IsFamilyTrade n (B.time isPlaneFun_one k) (B.time hU.isPlaneFun k) f hF hFt w
      (fun j => κ j ∘ G) e' ι) :
    ∃ a : ℂ, a ≠ 0 ∧ ∀ (l : List (Place (X.toPiece.restrict W hW))) l₁ l₂, IsSeparated l →
      List.Forall₂
        (Place.IsImage (X := X.toPiece.restrict W hW) (Subtype.val : W → X.toPiece)) l l₁ →
      List.Forall₂ (Place.IsImage ι) l l₂ → (∀ p ∈ l₁, ∀ j, Disjoint p.zeros (range (κ j))) →
      ∀ P, neckForm (fun t : J × Fin k => (h.isPart_new t.1).comp (hc.isPart t.2)) l₂ n
        (MvPolynomial.aeval (fun j => ∑ s, MvPolynomial.X (j, s)) P) =
          a * neckForm hκ l₁ n P := by
  obtain ⟨σ, hσ, -, hσb⟩ := K.exists_subNeck (j := 1) (by simp)
  obtain ⟨e, he, he'⟩ := hK.exists_isLateNeck hf hσb
  have hm (j) (x) : κ j (σ x) ∈ W ∧ ∀ h1, ι ⟨κ j (σ x), h1⟩ = e' j (e x) := by
    obtain ⟨x', h1, h2, h3⟩ := he' x
    rw [← h2, ← h3]
    exact ⟨(h.mem_iff_lt j x').2 (h1.trans_le (le_abs_self _)), h.apply_eq j x'⟩
  have hd (j) : Piece.IsPart (Y := X.toPiece.restrict W hW)
      (fun x => (⟨κ j (σ x), (hm j x).1⟩ : W)) :=
    ((hκ j).comp hσ).isPart_codRestrict W hW fun x => (hm j x).1
  have hk (j) : Piece.IsPart (e' j ∘ e) := by
    rw [← show ι ∘ (fun x => (⟨κ j (σ x), (hm j x).1⟩ : W)) = e' j ∘ e from
      funext fun x => (hm j x).2 _]
    exact h.isPart.comp (hd j)
  obtain ⟨a, ha, h1⟩ := h.exists_number
  refine ⟨a, by exact_mod_cast ha, fun l l₁ l₂ hl hl₁ hl₂ hlκ P => ?_⟩
  have hl₁' := (IsSeparated.of_isImage (Piece.isEmbedding_val W hW).isPart hl₁).1 hl
  have hl₂' := (IsSeparated.of_isImage h.isPart hl₂).1 hl
  have hle := h.toIsSwap.disjoint_zeros hfar hl₁ hl₂ fun p hp j =>
    (hlκ p hp j).mono_right (range_comp_subset_range _ _)
  have hdd : Pairwise (Disjoint on fun t : J × Fin k => range (e' t.1 ∘ c t.2)) := by
    rintro ⟨i, s⟩ ⟨j, t⟩ hij
    by_cases hj : i = j
    · subst hj
      have h2 := hc.disjoint (i := s) (j := t) fun h2 => hij (by rw [h2])
      simp only [onFun, range_comp]
      exact (disjoint_image_iff (h.isPart_new i).injective).2 h2
    · exact (h.disjoint_new hj).mono (range_comp_subset_range _ _) (range_comp_subset_range _ _)
  -- the copies are moved to late times
  have hκσ : Pairwise (Disjoint on fun j => range (κ j ∘ σ)) := fun i j hij =>
    (hκd hij).mono (range_comp_subset_range _ _) (range_comp_subset_range _ _)
  have h2 := neckForm_aeval (fun j => (hκ j).comp hσ) hκσ hn hX hl₁' hκ (p := id) hκd
    (fun j => range_comp_subset_range _ _) (fun j => subset_rfl) hlκ (Q := MvPolynomial.X) (by simp)
    (fun j i l hl hlj => by
      rw [neckForm_X_pow _ hκσ hn hX hl (t := j) fun p hp => (hlj p hp).mono_right
        (range_comp_subset_range _ _),
        number_subNeck hn hX (hκ j) hσ (by simp) hσb hl hlj]) P
  rw [MvPolynomial.aeval_X_left_apply] at h2
  -- the new necks are divided
  have hQ (j : J) : ∑ s : Fin k, MvPolynomial.X (R := ℂ) (j, s) =
      MvPolynomial.rename (Prod.mk j) (∑ s, MvPolynomial.X s) := by simp
  have h3 := neckForm_aeval
    (fun t : J × Fin k => (h.isPart_new t.1).comp (hc.isPart t.2)) hdd hn hX' hl₂' hk
    (p := Prod.fst) h.disjoint_new (fun t => range_comp_subset_range _ _)
    (fun j => range_comp_subset_range _ _) hle (Q := fun j => ∑ s, MvPolynomial.X (j, s))
    (fun j t ht => by
      classical
      rw [hQ] at ht
      obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 (MvPolynomial.vars_rename _ _ ht)
      rfl)
    (fun j i l hl hlj => by
      rw [hQ, ← map_pow, neckForm_rename _ hdd hn hX' hl (Prod.mk_right_injective j)
        fun p hp s => (hlj p hp).mono_right (range_comp_subset_range _ _)]
      exact hc.number_eq hn hv hK hX' he (h.isPart_new j) (hk j) hl hlj i) P
  rw [← h3, h2]
  refine LinearMap.congr_fun (g := (a : ℂ) • _)
    ((MvPolynomial.basisMonomials J ℂ).ext fun m => ?_) P
  rw [MvPolynomial.coe_basisMonomials, LinearMap.smul_apply, neckForm_monomial,
    neckForm_monomial, smul_eq_mul]
  have h4 {Y : TwistedSpace} {g : X.toPiece.restrict W hW → Y.toPiece}
      {d' : J → K.piece → Y.toPiece} (hd' : ∀ j, Piece.IsPart (d' j))
      (h4 : ∀ j x, g ⟨κ j (σ x), (hm j x).1⟩ = d' j x) :
      List.Forall₂ (Place.IsImage g) (Finset.univ.toList.flatMap fun j =>
        (K.slab.map (hd j)).places 0 (List.replicate (m j) ⟨_, K.isAngle_slab.map (hd j)⟩))
          (K.allPlaces hd' m) :=
    List.rel_flatMap (R := Eq) (by simp) fun j _ hj => hj ▸
      forall₂_isImage_of_part (hd j) (hd' j) (h4 j) (m j)
  have h5 := List.rel_append (h4 (g := (Subtype.val : W → X.toPiece)) (fun j => (hκ j).comp hσ)
    fun j x => rfl) hl₁
  exact_mod_cast congrArg (Rat.cast : ℚ → ℂ) (h1 _ _ _ ((IsSeparated.of_isImage
    (Piece.isEmbedding_val W hW).isPart h5).2 (isSeparated_allPlaces _ hκσ hl₁'
      (fun p hp j => (hlκ p hp j).mono_right (range_comp_subset_range _ _)) m)) h5
        (List.rel_append (h4 hk fun j x => (hm j x).2 _) hl₂))

end FurtherProofs.PropertyP
