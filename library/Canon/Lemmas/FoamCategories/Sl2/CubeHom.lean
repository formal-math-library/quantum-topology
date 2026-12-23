/-
Foams from the empty web into a complex of closed webs.
-/
import Canon.Lemmas.FoamCategories.Sl2.EdgeFoams
import Canon.Lemmas.FoamCategories.Sl2.WebComplex

/-!
# Foams into a complex of closed webs

Between increasing labels `0` and `2` a morphism from a shifted empty web to a shifted closed
web is the dotted cups of a chain of labellings of its circles, and the chains occur in one
degree.  So the morphisms from the empty web shifted by `-k` into a complex of closed webs are
families of chains, those of degree `k`, and composition with the differential applies the maps
of chains of the foams of its matrix.

## Main definitions

* `FoamCat.Sl2.totalMap`: the endomorphism of families of chains of a matrix of maps.

## Main results

* `FoamCat.Sl2.IsWebComplex.exists_chains`: morphisms into a complex of webs as chains.
-/

open CategoryTheory PresentedBicategory MatrixFactorization

noncomputable section

namespace FoamCat.Sl2

variable {m n n' : ℕ} {ℓ : Labels m} {w w' : List (Rung m)} {K : Type*} [Field K] {x : Bool → K}
  {φ : LadderColourings ℓ w ≃ (Fin n → Bool)} {q p : Finset (Fin n) → Cell m}

/-- Morphisms from a shifted empty web to a shifted closed web are chains. -/
theorem IsDottedCups.exists_chainHom (h : IsDottedCups x φ q p) (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2)
    (hw : wordAct Rung.act w (some ℓ) = some ℓ) (t₀ t : ℤ) :
    ∃ J : ((FoamZero.web [] t₀ (wordAct_nil _) : FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ)) ⟶
        FoamZero.web w t hw) →+ ((Fin n → Bool) → ℤ),
      Function.Injective J ∧
      (∀ F, F ∈ Set.range J ↔ ∀ L, F L ≠ 0 → 2 * (xCount L : ℤ) - n = t₀ - t) ∧
      ∀ η c (hc : c ∈ cellsDeg (some ℓ) [] w (t₀ - t)), η = webHom hc →
        c - stateCell q (J η) ∈ zeroIdeal (some ℓ) [] w := by
  have hex : ∀ η : (FoamZero.web [] t₀ (wordAct_nil _) : FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ)) ⟶
      FoamZero.web w t hw, ∃ F, ∀ c (hc : c ∈ cellsDeg (some ℓ) [] w (t₀ - t)), η = webHom hc →
        c - stateCell q F ∈ zeroIdeal (some ℓ) [] w := fun η => by
    obtain ⟨c₀, hc₀, rfl⟩ := exists_webHom η
    obtain ⟨F, hF⟩ := h.exists_stateCell h02 hc₀.1
    refine ⟨F, fun c hc e => ?_⟩
    have := sub_mem hF (webHom_eq_iff.1 e)
    rwa [show c₀ - stateCell q F - (c₀ - c) = c - stateCell q F by abel] at this
  choose J hJ using hex
  have huniq : ∀ η F c (hc : c ∈ cellsDeg (some ℓ) [] w (t₀ - t)), η = webHom hc →
      c - stateCell q F ∈ zeroIdeal (some ℓ) [] w → J η = F := fun η F c hc e hF =>
    h.stateCell_inj h02 (by
      have := sub_mem hF (hJ η c hc e)
      rwa [sub_sub_sub_cancel_left] at this)
  have hadd : ∀ η η', J (η + η') = J η + J η' := fun η η' => by
    obtain ⟨c, hc, e⟩ := exists_webHom η
    obtain ⟨c', hc', e'⟩ := exists_webHom η'
    refine huniq _ _ _ (add_mem hc hc') (by rw [e, e', webHom_add]) ?_
    rw [map_add, add_sub_add_comm]
    exact add_mem (hJ η c hc e) (hJ η' c' hc' e')
  refine ⟨AddMonoidHom.mk' J hadd, fun η η' e => ?_, fun F => ⟨?_, fun hF => ?_⟩, hJ⟩
  · obtain ⟨c, hc, hη⟩ := exists_webHom η
    obtain ⟨c', hc', hη'⟩ := exists_webHom η'
    rw [hη, hη', webHom_eq_iff]
    have h1 := hJ η c hc hη
    rw [show J η = J η' from e] at h1
    have := sub_mem h1 (hJ η' c' hc' hη')
    rwa [sub_sub_sub_cancel_right] at this
  · rintro ⟨η, rfl⟩ L hL
    obtain ⟨c, hc, hη⟩ := exists_webHom η
    exact h.stateCell_degree h02 hc.2 (hJ η c hc hη) hL
  · have hmem : stateCell q F ∈ cellsDeg (some ℓ) [] w (t₀ - t) := by
      rw [stateCell_eq]
      refine Submodule.sum_mem _ fun T _ => ?_
      by_cases h0 : F ((labelSetEquiv n).symm T) = 0
      · rw [h0, zero_smul]
        exact zero_mem _
      · refine Submodule.smul_mem _ _ (cellsDeg_of_eq (h.cup_mem T) ?_)
        rw [← hF _ h0, ← card_labelSetEquiv, Equiv.apply_symm_apply]
    refine ⟨webHom hmem, huniq _ _ _ hmem rfl ?_⟩
    rw [sub_self]
    exact zero_mem _

variable {S : Type} [Fintype S] {c : S → ℕ}

/-- The endomorphism of families of chains of a matrix of maps. -/
def totalMap (T : ∀ s t, ((Fin (c s) → Bool) → ℤ) →ₗ[ℤ] ((Fin (c t) → Bool) → ℤ)) :
    (∀ s, (Fin (c s) → Bool) → ℤ) →ₗ[ℤ] (∀ s, (Fin (c s) → Bool) → ℤ) :=
  LinearMap.pi fun t => ∑ s, (T s t).comp (LinearMap.proj s)

/-- The families of chains in height `i` and degree `k`. -/
def chainPiece (deg : S → ℤ) (c : S → ℕ) (i k : ℤ) :
    Submodule ℤ (∀ s, (Fin (c s) → Bool) → ℤ) where
  carrier := {F | ∀ s L, F s L ≠ 0 → deg s = i ∧ (c s : ℤ) - 2 * xCount L + deg s = k}
  add_mem' {F G} hF hG s L h := by
    by_cases h0 : F s L = 0
    · exact hG s L (by simpa [h0] using h)
    · exact hF s L h0
  zero_mem' _ _ h := absurd rfl h
  smul_mem' r F hF s L h := hF s L fun h0 => h (by simp [h0])

/-- **Morphisms from the empty web into a complex of closed webs are chains.** -/
theorem IsWebComplex.exists_chains (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2)
    {C : CochainComplex (FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ)) ℤ}
    {word : S → List (Rung m)} {deg : S → ℤ} {mat : S → S → Cell m}
    (hC : IsWebComplex C word deg mat)
    {φ : ∀ s, LadderColourings ℓ (word s) ≃ (Fin (c s) → Bool)}
    {q p : ∀ s, Finset (Fin (c s)) → Cell m} (hcups : ∀ s, IsDottedCups x (φ s) (q s) (p s))
    {T : ∀ s t, ((Fin (c s) → Bool) → ℤ) →ₗ[ℤ] ((Fin (c t) → Bool) → ℤ)}
    (hT : ∀ s t F, stateCell (q t) (T s t F) - stateCell (q s) F * mat s t ∈
      zeroIdeal (some ℓ) [] (word t)) (k : ℤ) :
    ∃ J : ∀ i, ((FoamZero.web [] (-k) (wordAct_nil _) : FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ)) ⟶
        C.X i) →+ (∀ s, (Fin (c s) → Bool) → ℤ),
      (∀ i, Function.Injective (J i)) ∧
      (∀ i F, F ∈ chainPiece deg c i k ↔ F ∈ Set.range (J i)) ∧
      ∀ i η, J (i + 1) (η ≫ C.d i (i + 1)) = totalMap T (J i η) := by
  obtain ⟨A, hw, hm, e, rfl, hmat⟩ := hC
  choose j hjinj hjrange hj using fun s => (hcups s).exists_chainHom h02 (hw s) (-k) (-A.deg s)
  have hstep : ∀ s t η, j t (η ≫ webHom (hm s t)) = T s t (j s η) := fun s t η => by
    obtain ⟨a, ha, rfl⟩ := exists_webHom η
    refine (hcups t).stateCell_inj h02 ?_
    have h1 := hj t _ _ (cellsDeg_of_eq (mul_mem_cellsDeg ha (hm s t)) (by omega))
      (webHom_comp (hv := hw s) (hc := ha) (hd := hm s t))
    have h2 := mul_mem_ideal_of_mem_cells (hj s _ a ha rfl) (hm s t).1
    rw [sub_mul] at h2
    have h3 := sub_mem (sub_mem h2 h1) (hT s t (j s (webHom ha)))
    rwa [show a * mat s t - stateCell (q s) (j s (webHom ha)) * mat s t -
        (a * mat s t - stateCell (q t) (j t (webHom ha ≫ webHom (hm s t)))) -
        (stateCell (q t) (T s t (j s (webHom ha))) -
          stateCell (q s) (j s (webHom ha)) * mat s t) =
        stateCell (q t) (j t (webHom ha ≫ webHom (hm s t))) -
          stateCell (q t) (T s t (j s (webHom ha))) by abel] at h3
  let pr : ∀ i s, C.X i ⟶ FoamZero.web (word s) (-A.deg s) (hw s) := fun i s =>
    A.π i s ≫ (e s).hom
  refine ⟨fun i => AddMonoidHom.mk' (fun η s => j s (η ≫ pr i s)) fun η η' => funext fun s => by
    rw [Pi.add_apply, Preadditive.add_comp, map_add], fun i η η' h => ?_,
    fun i F => ⟨fun hF => ?_, ?_⟩, fun i η => funext fun t => ?_⟩
  · have hs : ∀ s, η ≫ A.π i s = η' ≫ A.π i s := fun s => by
      refine (cancel_mono (e s).hom).1 ?_
      simpa only [pr, Category.assoc] using hjinj s (congrFun h s)
    rw [← Category.comp_id η, ← Category.comp_id η', ← A.sum_π_ι i, Preadditive.comp_sum,
      Preadditive.comp_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [← Category.assoc, hs, Category.assoc]
  · choose η hη using fun s : S => (hjrange s (F s)).2 fun L hL => by
      have := hF s L hL
      omega
    refine ⟨∑ s, η s ≫ (e s).inv ≫ A.ι i s, funext fun t => ?_⟩
    show j t ((∑ s, η s ≫ (e s).inv ≫ A.ι i s) ≫ A.π i t ≫ (e t).hom) = F t
    rw [Preadditive.sum_comp, Fintype.sum_eq_single t fun s hs => by
      rw [Category.assoc, Category.assoc, ← Category.assoc (A.ι i s), A.ι_π_of_ne i s t hs]
      simp]
    by_cases hi : i = A.deg t
    · subst hi
      rw [← hη t]
      congr 1
      rw [Category.assoc, Category.assoc, ← Category.assoc (A.ι _ t), A.ι_π_self]
      simp
    · rw [A.ι_eq_zero i t hi]
      simp only [Limits.comp_zero, Limits.zero_comp, map_zero]
      funext L
      by_contra hL
      exact hi (hF t L (Ne.symm hL)).1.symm
  · rintro ⟨η, rfl⟩ s L hL
    have hL' : j s (η ≫ pr i s) L ≠ 0 := hL
    have hd : A.deg s = i := by
      by_contra hne
      refine hL' ?_
      simp only [pr, A.π_eq_zero i s (Ne.symm hne), Limits.zero_comp, Limits.comp_zero, map_zero,
        Pi.zero_apply]
    have := (hjrange s _).1 ⟨_, rfl⟩ L hL'
    omega
  · show j t ((η ≫ C.d i (i + 1)) ≫ A.π (i + 1) t ≫ (e t).hom) =
      totalMap T (fun s => j s (η ≫ pr i s)) t
    rw [Category.assoc, ← Category.assoc (C.d i (i + 1)), A.d_π, Preadditive.sum_comp,
      Preadditive.comp_sum, map_sum]
    simp only [totalMap, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.proj_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← hstep, ← hmat]
    simp [pr]

end FoamCat.Sl2
