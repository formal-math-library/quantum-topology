import Canon.HigherCat.Adjoints
import Canon.Lemmas.CobordismGeneral.Values.HoPullbackLifting
import Canon.Lemmas.HigherCat.AdjunctionUnit
import Canon.Lemmas.HigherCat.CoherentExhaust

/-!
# Adjoint pairs along levelwise trivial fibrations

A map of simplicial spaces that lifts against monomorphisms at every level does so on spaces of
arrows and of composition witnesses.  So it induces bijections of the arrows of the homotopy
categories with given end points and reflects their composition, and a map of bisimplicial spaces
that lifts against monomorphisms at every level preserves and reflects adjoint pairs.

## Main results

* `HigherCat.TrivialFibration.exists_app_eq`: such maps are surjective on vertices.
* `HigherCat.TrivialFibration.isAdjointPair_iff`: they preserve and reflect adjoint pairs.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  MorphismProperty

namespace HigherCat.TrivialFibration

section SSet

/-- A map that lifts against monomorphisms is surjective on vertices. -/
theorem exists_app_eq {K L : SSet.{u}} {p : K ⟶ L} (hp : (monomorphisms SSet.{u}).rlp p)
    (y : L _⦋0⦌) : ∃ x : K _⦋0⦌, p.app (op ⦋0⦌) x = y := by
  have : HasLiftingProperty (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι p :=
    hp _ (monomorphisms.infer_property _)
  have sq : CommSq (SSet.Subcomplex.isInitialBot.to K) (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι p
      (SSet.yonedaEquiv.symm y) :=
    ⟨SSet.Subcomplex.isInitialBot.hom_ext _ _⟩
  refine ⟨SSet.yonedaEquiv sq.lift, ?_⟩
  rw [← SSet.yonedaEquiv_comp, sq.fac_right, Equiv.apply_symm_apply]

/-- Identity maps lift against monomorphisms. -/
theorem rlp_id (K : SSet.{u}) : (monomorphisms SSet.{u}).rlp (𝟙 K) := fun _ _ i _ =>
  (inferInstance : HasLiftingProperty i (𝟙 K))

/-- Maps that lift against monomorphisms are closed under products of two maps. -/
theorem rlp_tensorHom {K L K' L' : SSet.{u}} {p : K ⟶ L} {p' : K' ⟶ L'}
    (h : (monomorphisms SSet.{u}).rlp p) (h' : (monomorphisms SSet.{u}).rlp p') :
    (monomorphisms SSet.{u}).rlp (p ⊗ₘ p') := by
  intro A B i hi
  refine ⟨fun {s t} sq => ?_⟩
  have := h i hi
  have := h' i hi
  have sq₁ : CommSq (s ≫ fst _ _) i p (t ≫ fst _ _) :=
    ⟨by rw [Category.assoc, ← tensorHom_fst p p', sq.w_assoc]⟩
  have sq₂ : CommSq (s ≫ snd _ _) i p' (t ≫ snd _ _) :=
    ⟨by rw [Category.assoc, ← tensorHom_snd p p', sq.w_assoc]⟩
  refine CommSq.HasLift.mk' ⟨lift sq₁.lift sq₂.lift, ?_, ?_⟩
  · ext : 1 <;> simp [sq₁.fac_left, sq₂.fac_left]
  · ext : 1 <;> simp [sq₁.fac_right, sq₂.fac_right]

end SSet

section Arrows

variable {X X' : SimplicialObject SSet.{u}} {φ : X ⟶ X'}
  (hφ : ∀ m, (monomorphisms SSet.{u}).rlp (φ.app m))

include hφ

/-- The classes of arrows between two points are those between their images. -/
theorem bijective_mapπ₀_mapSpace (x y : (X _⦋0⦌) _⦋0⦌) :
    Function.Bijective (SSet.mapπ₀ (mapSpace.map φ x y)) :=
  (isWeakEquivalence_of_rlp_monomorphisms (hoPullback.rlp_monomorphisms_map _ _ _ _ _ (hφ _)
    (rlp_id _) (rlp_tensorHom (hφ _) (hφ _)))).bijective_mapπ₀

/-- An arrow between images of two points is the image of an arrow between the points. -/
theorem exists_arrow (u : HoArrow X') {x y : (X _⦋0⦌) _⦋0⦌}
    (hs : u.src = (φ.app (op ⦋0⦌)).app (op ⦋0⦌) x)
    (ht : u.tgt = (φ.app (op ⦋0⦌)).app (op ⦋0⦌) y) :
    ∃ v : HoArrow X, v.src = x ∧ v.tgt = y ∧ v.map φ = u := by
  obtain ⟨a, b, c⟩ := u
  change a = _ at hs
  change b = _ at ht
  subst hs ht
  obtain ⟨c', rfl⟩ := (bijective_mapπ₀_mapSpace hφ x y).2 c
  exact ⟨⟨x, y, c'⟩, rfl, rfl, rfl⟩

/-- Arrows with the same end points and the same image are equal. -/
theorem arrow_ext {u v : HoArrow X} (hs : u.src = v.src) (ht : u.tgt = v.tgt)
    (h : u.map φ = v.map φ) : u = v := by
  obtain ⟨x, y, c⟩ := u
  obtain ⟨x', y', c'⟩ := v
  change x = x' at hs
  change y = y' at ht
  subst hs ht
  have h' := eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2
  obtain rfl : c = c' := (bijective_mapπ₀_mapSpace hφ x y).1 h'
  rfl

/-- Composition of composable arrows is reflected. -/
theorem isComposite_of_map {u v w : HoArrow X} (h₁ : u.tgt = v.src) (h₂ : w.src = u.src)
    (h₃ : w.tgt = v.tgt) (h : HoArrow.IsComposite (u.map φ) (v.map φ) (w.map φ)) :
    HoArrow.IsComposite u v w := by
  obtain ⟨x, y, a⟩ := u
  obtain ⟨y', z, b⟩ := v
  obtain ⟨x', z', c⟩ := w
  change y = y' at h₁
  change x' = x at h₂
  change z' = z at h₃
  subst x' y' z'
  obtain ⟨x₁, y₁, z₁, a', b', c', ⟨t, ht₁, ht₂, ht₃⟩, e₁, e₂, e₃⟩ := h
  obtain ⟨rfl, e₁⟩ := Sigma.mk.inj e₁
  obtain ⟨rfl, e₁⟩ := Sigma.mk.inj (eq_of_heq e₁)
  obtain ⟨-, e₂⟩ := Sigma.mk.inj e₂
  obtain ⟨rfl, e₂⟩ := Sigma.mk.inj (eq_of_heq e₂)
  obtain ⟨-, e₃⟩ := Sigma.mk.inj e₃
  obtain ⟨-, e₃⟩ := Sigma.mk.inj (eq_of_heq e₃)
  obtain ⟨s, rfl⟩ := exists_app_eq (p := compSpace.map φ x y z)
    (hoPullback.rlp_monomorphisms_map _ _ _ _ _ (hφ _) (rlp_id _)
      (rlp_tensorHom (hφ _) (rlp_tensorHom (hφ _) (hφ _)))) t
  refine ⟨x, y, z, a, b, c, ⟨s, ?_, ?_, ?_⟩, rfl, rfl, rfl⟩
  · refine (bijective_mapπ₀_mapSpace hφ x y).1
      ((SSet.mapπ₀_mk _ _).trans (Eq.trans ?_ (ht₁.trans (eq_of_heq e₁).symm)))
    exact congrArg SSet.π₀.mk
      (congrArg (fun f => f.app (op ⦋0⦌) s) (compSpace.map_first φ x y z)).symm
  · refine (bijective_mapπ₀_mapSpace hφ y z).1
      ((SSet.mapπ₀_mk _ _).trans (Eq.trans ?_ (ht₂.trans (eq_of_heq e₂).symm)))
    exact congrArg SSet.π₀.mk
      (congrArg (fun f => f.app (op ⦋0⦌) s) (compSpace.map_second φ x y z)).symm
  · refine (bijective_mapπ₀_mapSpace hφ x z).1
      ((SSet.mapπ₀_mk _ _).trans (Eq.trans ?_ (ht₃.trans (eq_of_heq e₃).symm)))
    exact congrArg SSet.π₀.mk
      (congrArg (fun f => f.app (op ⦋0⦌) s) (compSpace.map_composite φ x y z)).symm

/-- Invertible arrows are reflected. -/
theorem isIso_of_map {u : HoArrow X} (h : (u.map φ).IsIso) : u.IsIso := by
  obtain ⟨⟨v, hv⟩, v', hv'⟩ := h
  obtain ⟨w, ws, wt, rfl⟩ := exists_arrow hφ v (x := u.tgt) (y := u.src) hv.endpoints.1.symm
    (hv.endpoints.2.2.symm.trans (HoArrow.tgt_id _))
  obtain ⟨w', ws', wt', rfl⟩ := exists_arrow hφ v' (x := u.tgt) (y := u.src)
    (hv'.endpoints.2.1.symm.trans (HoArrow.src_id _)) hv'.endpoints.1
  refine ⟨⟨w, isComposite_of_map hφ ws.symm (HoArrow.src_id _) ((HoArrow.tgt_id _).trans wt.symm)
    ?_⟩, w', isComposite_of_map hφ wt' ((HoArrow.src_id _).trans ws'.symm) (HoArrow.tgt_id _) ?_⟩
  · rwa [HoArrow.map_id_arrow]
  · rwa [HoArrow.map_id_arrow]

end Arrows

section Adjoints

variable {Y Y' : SimplicialObject (SimplicialObject SSet.{u})}

/-- The face `d₁` of the triangle on the vertices `a ≤ b ≤ c` of a simplex is its edge from `a`
to `c`. -/
theorem δ_one_triangleOf {n : ℕ} (ω : ((Y _⦋n⦌) _⦋0⦌) _⦋0⦌) {a b c : Fin (n + 1)}
    (hab : a ≤ b) (hbc : b ≤ c) :
    ((Y.δ 1).app (op ⦋0⦌)).app (op ⦋0⦌) (triangleOf Y ω a b c) = edgeOf Y ω a c := by
  have h : SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.mkOfLeComp a (a ⊔ b) (a ⊔ b ⊔ c)
      le_sup_left le_sup_left = SimplexCategory.mkOfLe a (a ⊔ c) le_sup_left := by
    ext i
    fin_cases i <;> simp [SimplexCategory.δ, SimplexCategory.mkOfLeComp, SimplexCategory.mkOfLe,
      sup_of_le_right hab, sup_of_le_right hbc, sup_of_le_right (hab.trans hbc)]
  unfold triangleOf edgeOf
  rw [← h]
  exact map_op_map_op _ _ ω

/-- The degenerate edge at the first vertex of an edge of a simplex. -/
theorem σ_zero_δ_one_edgeOf {n : ℕ} (ω : ((Y _⦋n⦌) _⦋0⦌) _⦋0⦌) (a b : Fin (n + 1)) :
    ((Y.σ 0).app (op ⦋0⦌)).app (op ⦋0⦌) (((Y.δ 1).app (op ⦋0⦌)).app (op ⦋0⦌)
      (edgeOf Y ω a b)) = edgeOf Y ω a a := by
  have h : SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (1 : Fin 2) ≫
      SimplexCategory.mkOfLe a (a ⊔ b) le_sup_left =
        SimplexCategory.mkOfLe a (a ⊔ a) le_sup_left := by
    ext i
    fin_cases i
    · rfl
    · exact congrArg Fin.val (max_self a).symm
  unfold edgeOf
  rw [← h]
  exact (congrArg _ (map_op_map_op _ _ ω)).trans (map_op_map_op _ _ ω)

variable {φ : Y ⟶ Y'} (hφ : ∀ a b, (monomorphisms SSet.{u}).rlp ((φ.app a).app b))

include hφ

/-- The 4-simplices presenting adjunctions are reflected. -/
theorem unitCounitCell_of_map {ω : ((Y _⦋4⦌) _⦋0⦌) _⦋0⦌}
    (h : UnitCounitCell Y' (((φ.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω)) :
    UnitCounitCell Y ω := by
  refine (unitCounitCell_iff_adjunctionArrows ω).2 ?_
  obtain ⟨A', B', C', D', T₁, T₂, hAs, hAt, hBs, hBt, hCs, hCt, hDs, hDt, hTs, hTt, hT, hT', hA,
    hB, hC, hD, hu, hv, ⟨z₁, hz, hz'⟩, ⟨z₂, hw, hw'⟩⟩ :=
    (unitCounitCell_iff_adjunctionArrows _).1 h
  simp only [triangleOf_map] at hAs hAt hBs hBt hCs hCt hDs hDt hTs hTt
  simp only [edgeOf_map] at hA hB hC hD hz' hw'
  have w₁ := hφ (op ⦋1⦌)
  have w₂ := hφ (op ⦋2⦌)
  obtain ⟨A, Aa, Az, rfl⟩ := exists_arrow w₂ A' hAs hAt
  obtain ⟨B, Ba, Bz, rfl⟩ := exists_arrow w₂ B' hBs hBt
  obtain ⟨C, Ca, Cz, rfl⟩ := exists_arrow w₂ C' hCs hCt
  obtain ⟨D, Da, Dz, rfl⟩ := exists_arrow w₂ D' hDs hDt
  obtain ⟨T, Ta, Tz, rfl⟩ := exists_arrow w₂ T₁ hTs hTt
  obtain ⟨T', Ua, Uz, rfl⟩ := exists_arrow w₂ T₂
    (x := triangleOf Y ω 2 3 4) (y := triangleOf Y ω 0 1 2)
    (hT.endpoints.1.symm.trans hTt) (hT'.endpoints.1.trans hTs)
  have hδ : ∀ (u : HoArrow (Y _⦋2⦌)) (i : Fin 3),
      (u.map (φ.app (op ⦋2⦌))).map (Y'.δ i) = (u.map (Y.δ i)).map (φ.app (op ⦋1⦌)) :=
    fun u i => HoArrow.map_map_op φ (SimplexCategory.δ i) u
  have hσ : ∀ u : HoArrow (Y _⦋1⦌),
      ((u.map (φ.app (op ⦋1⦌))).map (Y'.δ 1)).map (Y'.σ 0) =
        ((u.map (Y.δ 1)).map (Y.σ 0)).map (φ.app (op ⦋1⦌)) := fun u =>
    (congrArg (HoArrow.map (Y'.σ 0)) (HoArrow.map_map_op φ (SimplexCategory.δ 1) u :
      (u.map (φ.app (op ⦋1⦌))).map (Y'.δ 1) = (u.map (Y.δ 1)).map (φ.app (op ⦋0⦌)))).trans
      (HoArrow.map_map_op φ (SimplexCategory.σ 0) _)
  rw [hδ, ← HoArrow.map_id_arrow] at hA hB hC hD
  simp only [hδ, hσ] at hu hv hz hw hz' hw'
  obtain ⟨z, za, zz, rfl⟩ := exists_arrow w₁ z₁ (x := edgeOf Y ω 3 4) (y := edgeOf Y ω 1 2)
    (by rw [hz.endpoints.2.1, HoArrow.src_map, HoArrow.src_map, Aa,
      δ_one_triangleOf ω (by decide) (by decide)])
    (by rw [hz.endpoints.2.2, HoArrow.tgt_map, HoArrow.tgt_map, Bz,
      δ_one_triangleOf ω (by decide) (by decide)])
  obtain ⟨w, wa, wz, rfl⟩ := exists_arrow w₁ z₂ (x := edgeOf Y ω 0 1) (y := edgeOf Y ω 2 3)
    (by rw [hw.endpoints.2.1, HoArrow.src_map, HoArrow.src_map, Ca,
      δ_one_triangleOf ω (by decide) (by decide)])
    (by rw [hw.endpoints.2.2, HoArrow.tgt_map, HoArrow.tgt_map, Dz,
      δ_one_triangleOf ω (by decide) (by decide)])
  rw [← HoArrow.map_id_arrow] at hz' hw'
  rw [HoArrow.src_map, ← HoArrow.map_id_arrow] at hT
  rw [HoArrow.tgt_map, ← HoArrow.map_id_arrow] at hT'
  refine ⟨A, B, C, D, T, T', Aa, Az, Ba, Bz, Ca, Cz, Da, Dz, Ta, Tz,
    isComposite_of_map w₂ (Tz.trans Ua.symm) (HoArrow.src_id _)
      ((HoArrow.tgt_id _).trans (Ta.trans Uz.symm)) hT,
    isComposite_of_map w₂ (Uz.trans Ta.symm) ((HoArrow.src_id _).trans (Tz.trans Ua.symm))
      (HoArrow.tgt_id _) hT',
    arrow_ext w₁ ?_ ?_ hA, arrow_ext w₁ ?_ ?_ hB, arrow_ext w₁ ?_ ?_ hC, arrow_ext w₁ ?_ ?_ hD,
    isComposite_of_map w₁ ?_ ?_ ?_ hu, isComposite_of_map w₁ ?_ ?_ ?_ hv,
    ⟨z, isComposite_of_map w₁ ?_ ?_ ?_ hz, isComposite_of_map w₁ ?_ ?_ ?_ hz'⟩,
    ⟨w, isComposite_of_map w₁ ?_ ?_ ?_ hw, isComposite_of_map w₁ ?_ ?_ ?_ hw'⟩⟩
  all_goals simp (disch := decide) only [HoArrow.src_map, HoArrow.tgt_map, HoArrow.src_id,
      HoArrow.tgt_id,
      Aa, Az, Ba, Bz, Ca, Cz, Da, Dz, Ta, Tz, Ua, Uz, za, zz, wa, wz, δ_zero_triangleOf,
      δ_one_triangleOf, δ_two_triangleOf]
  · exact (congrArg (fun e => ((Y.σ 0).app (op ⦋0⦌)).app (op ⦋0⦌)
      (((Y.δ 1).app (op ⦋0⦌)).app (op ⦋0⦌) e))
        (δ_zero_triangleOf ω (by decide) (by decide))).trans (σ_zero_δ_one_edgeOf ω 1 2)
  · exact ((congrArg (fun e => ((Y.σ 0).app (op ⦋0⦌)).app (op ⦋0⦌)
      (((Y.δ 1).app (op ⦋0⦌)).app (op ⦋0⦌) e))
        (δ_zero_triangleOf ω (by decide) (by decide))).trans (σ_zero_δ_one_edgeOf ω 3 4)).symm

/-- **A map of bisimplicial spaces that lifts against monomorphisms at every level preserves and
reflects adjoint pairs.** -/
theorem isAdjointPair_iff (l r : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌) :
    AdmitsAdjoints.IsAdjointPair Y' (((φ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) l)
        (((φ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) r) ↔
      AdmitsAdjoints.IsAdjointPair Y l r := by
  refine ⟨?_, exists_simplex_edges_map φ (fun _ => UnitCounitCell.map φ) 1 2 2 3 l r⟩
  rintro ⟨ω', hω, ⟨e, he, es, et⟩, e', he', es', et'⟩
  obtain ⟨ω, rfl⟩ := exists_app_eq (hφ _ _) ω'
  rw [edgeOf_map] at et et'
  obtain ⟨u, us, ut, rfl⟩ := exists_arrow (hφ _) e es et
  obtain ⟨u', us', ut', rfl⟩ := exists_arrow (hφ _) e' es' et'
  exact ⟨ω, unitCounitCell_of_map hφ hω, ⟨u, isIso_of_map (hφ _) he, us, ut⟩, u',
    isIso_of_map (hφ _) he', us', ut'⟩

end Adjoints

end HigherCat.TrivialFibration
