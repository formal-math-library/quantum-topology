/-
The digon of two 1-facets is a sum of shifted identities.
-/
import Canon.Lemmas.FoamCategories.FoamCalculus.Blister
import Canon.Lemmas.FoamCategories.Foamation.FoamRep

/-!
# The digon of two `1`-facets

* `FurtherTheory.blister_two_dots`: a blister with a dot on each side is zero.
* `FurtherTheory.nonempty_digon_two_iso`: in `nFoam` the digon of two `1`-facets is the identity web
  shifted up and down by one.

The digon of two facets of any labels is decomposed in `FurtherTheory.nonempty_digon_iso`.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory

namespace FurtherTheory

open FoamCat FoamCat.FoamTwoCategory FoamHomogeneous

variable {k : Type u} [CommRing k] {n : ℕ}

/-- A blister with a dot on each side is zero. -/
theorem blister_two_dots : FoamEq k 2 (some [2]) [] []
    (pieceCell k [] (.cup 1 1) [] * (digonDotBack [] [] k * digonDot [] [] k) *
      pieceCell k [] (.cap 1 1) []) 0 := by
  set C := pieceCell k [] (.cup 1 1) []
  set K := pieceCell k [] (.cap 1 1) []
  set F := digonDot [] [] k
  set B := digonDotBack [] [] k
  have hC : C ∈ foamCells k 2 (some [2]) [] [.merge 0, .split 0 1] :=
    pieceCell_cup_mem (k := k) (n := 2) [] 1 1 [] le_rfl
  have hK : K ∈ foamCells k 2 (some [2]) [.merge 0, .split 0 1] [] :=
    pieceCell_cap_mem (k := k) (n := 2) [] 1 1 [] le_rfl
  set E₂ := facetDecor k [] 2 [] (MvPolynomial.X (1 : Fin 2))
  have hE₂ : E₂ ∈ foamCells k 2 (some [2]) [] [] := facetDecor_mem (k := k) [] 2 [] _
  have e₃ : FoamEq k 2 (some [2]) [.merge 0, .split 0 1] [.merge 0, .split 0 1]
      (whisk k [.merge 0, .split 0 1] [] E₂) (B * F) := by
    have key := dot_migration (k := k) (n := 2) [] [] 1 1 (1 : Fin (1 + 1))
    have e := key.whisk (o := some [2]) [.merge 0] [] rfl
      (X := [.merge 0, .split 0 1]) (Y := [.merge 0, .split 0 1]) rfl rfl
    simp [Finset.sum_range_succ, elemSymm, facetDecor_X_zero, whisk_whisk] at e
    have hz : ∀ L a R, facetDecor k L a R 0 = 0 := fun _ _ _ => by simp [facetDecor]
    simpa [hz, E₂, B, F, digonDot, digonDotBack, mergeWord, splitWord, eraseZeros] using e
  have e := FoamEq.exchange hE₂ (wordAct_nil _) hC
  simp only [whisk_nil, List.append_nil] at e
  refine (((FoamEq.mul_left hC e₃.symm).trans e).mul_right hK).trans ?_
  rw [mul_assoc]
  simpa using FoamEq.mul_left hE₂ (blister_eq_zero (k := k) (n := 2) [] [] le_rfl)

/-- In `nFoam` the digon on a sequence that erases to `(2)` is the sum of the identity web shifted
up and down by one. -/
theorem nonempty_digon_two_iso (x : NFoamDiagrams k 2) (h : eraseObject (label x) = some [2]) :
    let g : x ⟶ x := web [.merge 0, .split 0 1] (by rw [h]; rfl)
    let a : NFoam k 2 := FormalSums.of ⟨x⟩
    Nonempty ((Shifted.oneSum (Shifted.shift g 0) : a ⟶ a) ≅
      (⟨Bool, fun b => Shifted.shift (𝟙 x) (if b then -1 else 1)⟩ : a ⟶ a)) := by
  intro g a
  set C := pieceCell k [] (.cup 1 1) []
  set K := pieceCell k [] (.cap 1 1) []
  set F := digonDot [] [] k
  set B := digonDotBack [] [] k
  have hC : C ∈ cellsBetween (𝟙 x) g := by
    show C ∈ foamCells k 2 (eraseObject (label x)) _ _
    rw [h]; exact pieceCell_cup_mem (k := k) (n := 2) [] 1 1 [] le_rfl
  have hK : K ∈ cellsBetween g (𝟙 x) := by
    show K ∈ foamCells k 2 (eraseObject (label x)) _ _
    rw [h]; exact pieceCell_cap_mem (k := k) (n := 2) [] 1 1 [] le_rfl
  have hF : F ∈ cellsBetween g g := by
    show F ∈ foamCells k 2 (eraseObject (label x)) _ _
    rw [h]; exact digonDot_mem (k := k) (n := 2) [] []
  have hB : B ∈ cellsBetween g g := by
    show B ∈ foamCells k 2 (eraseObject (label x)) _ _
    rw [h]; exact digonDotBack_mem (k := k) (n := 2) [] []
  have dC : IsDeg C (-1) := isDeg_pieceCell [] (.cup 1 1) []
  have dK : IsDeg K (-1) := isDeg_pieceCell [] (.cap 1 1) []
  have dF : IsDeg F 2 := isDeg_whisk _ _ (isDeg_pieceCell [1] (.dot 1 0) [])
  have dB : IsDeg B 2 := isDeg_whisk _ _ (isDeg_pieceCell [] (.dot 1 0) [1])
  let M : a ⟶ a := Shifted.oneSum (Shifted.shift g 0)
  let N : a ⟶ a := ⟨Bool, fun b => Shifted.shift (𝟙 x) (if b then -1 else 1)⟩
  have dp : ∀ b : Bool, IsDeg (if b then F * K else (-1 : k) • K) (0 - if b then -1 else 1) := by
    rintro (_ | _)
    exacts [of_eq (isDeg_smul _ dK) (by simp), of_eq (isDeg_mul dF dK) (by simp)]
  have dq : ∀ b : Bool, IsDeg (if b then C else C * B) ((if b then -1 else 1) - 0) := by
    rintro (_ | _)
    exacts [of_eq (isDeg_mul dC dB) (by simp), of_eq dC (by simp)]
  let P : M ⟶ N := fun _ b =>
    ⟨foam g (𝟙 x) (if b then F * K else (-1 : k) • K), NFoamDiagrams.foam_mem_deg (dp b).mem⟩
  let Q : N ⟶ M := fun b _ =>
    ⟨foam (𝟙 x) g (if b then C else C * B), NFoamDiagrams.foam_mem_deg (dq b).mem⟩
  have hP : FoamRep P fun _ (b : Bool) => if b then F * K else (-1 : k) • K := by
    rintro _ (_ | _)
    exacts [⟨Submodule.smul_mem _ _ hK, rfl⟩, ⟨mul_mem_cells hF hK, rfl⟩]
  have hQ : FoamRep Q fun (b : Bool) _ => if b then C else C * B := by
    rintro (_ | _) _
    exacts [⟨mul_mem_cells hC hB, rfl⟩, ⟨hC, rfl⟩]
  have e₁ : FoamEq k 2 (some [2]) [] [] (C * F * K) 1 := blister_dot (n := 2) [] [] le_rfl
  have e₂ : FoamEq k 2 (some [2]) [] [] (C * B * K) (-1) := blister_dotBack (n := 2) [] [] le_rfl
  have e₀ : FoamEq k 2 (some [2]) [] [] (C * K) 0 := blister_eq_zero (n := 2) [] [] le_rfl
  have e₃ := digon_eq (k := k) (n := 2) [] [] le_rfl
  refine ⟨⟨P, Q, (hP.comp hQ).ext (foamRep_id M) fun _ _ => ?_,
    (hQ.comp hP).ext (foamRep_id N) ?_⟩⟩
  · show FoamEq k 2 (eraseObject (label x)) (word g) (word g) _ _
    rw [h]
    have e : FoamEq k 2 (some [2]) (word g) (word g) 1 (F * K * C - K * C * B) := e₃
    simpa [FoamEq, oneMat, mul_assoc, sub_eq_add_neg, M, N] using e.symm
  · rintro (_ | _) (_ | _)
    all_goals (show FoamEq k 2 (eraseObject (label x)) [] [] _ _; rw [h])
    · simpa [oneMat, mul_assoc, M] using e₂.smul (-1 : k)
    · simpa [oneMat, mul_assoc, M] using (blister_two_dots (k := k))
    · simpa [oneMat, mul_assoc, M] using e₀.smul (-1 : k)
    · simpa [oneMat, mul_assoc, M] using e₁

end FurtherTheory
