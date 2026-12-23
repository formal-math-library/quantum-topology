import Canon.HigherCat.Duals
import Canon.Lemmas.HigherCat.AdjunctionUnit
import Canon.Lemmas.HigherCat.CospanInvariance
import Canon.Lemmas.HigherCat.LoopingPath

/-!
# Adjoint pairs along levelwise weak equivalences

A levelwise weak homotopy equivalence of simplicial spaces with Kan levels induces bijections of
the arrows of the homotopy categories with given end points and reflects their composition. So a
levelwise weak homotopy equivalence of bisimplicial spaces reflects the 4-simplices presenting
adjunctions and the adjoint pairs. Through the diagram of paths, being such a 4-simplex and being
an adjoint pair only depend on path components.

## Main results

* `HigherCat.AdmitsAdjoints.IsAdjunctionCell.of_map`: reflection of adjunctions.
* `HigherCat.Bridge.isAdjunctionCell_of_π₀_eq`: dependence on the path component.
* `HigherCat.Bridge.isAdjointPair_of_map`, `HigherCat.Bridge.isAdjointPair_of_π₀_eq`: the same for
  adjoint pairs.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits

namespace HigherCat

section Arrows

variable {X X' : SimplicialObject SSet.{u}} (φ : X ⟶ X')
  (hX : ∀ m, SSet.KanComplex (X.obj m)) (hX' : ∀ m, SSet.KanComplex (X'.obj m))
  (hφ : ∀ m, IsWeakEquivalence (φ.app m))

include hX hX' hφ

/-- A levelwise weak equivalence induces bijections of the classes of arrows between two
points. -/
theorem mapSpace.bijective_mapπ₀_map (x y : (X _⦋0⦌) _⦋0⦌) :
    Function.Bijective (SSet.mapπ₀ (mapSpace.map φ x y)) := by
  have := hX (op ⦋1⦌); have := hX' (op ⦋1⦌); have := hX (op ⦋0⦌); have := hX' (op ⦋0⦌)
  have := kanComplex_tensor (X _⦋0⦌) (X _⦋0⦌)
  have := kanComplex_tensor (X' _⦋0⦌) (X' _⦋0⦌)
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  exact (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (hφ _) (isWeakEquivalence_id _)
    (isWeakEquivalence_tensorHom_of_kanComplex (hφ _) (hφ _)) _ _).bijective_mapπ₀

/-- A levelwise weak equivalence induces bijections of the classes of composition witnesses
between three points. -/
theorem compSpace.bijective_mapπ₀_map (x y z : (X _⦋0⦌) _⦋0⦌) :
    Function.Bijective (SSet.mapπ₀ (compSpace.map φ x y z)) := by
  have := hX (op ⦋2⦌); have := hX' (op ⦋2⦌); have := hX (op ⦋0⦌); have := hX' (op ⦋0⦌)
  have := kanComplex_tensor (X _⦋0⦌) (X _⦋0⦌)
  have := kanComplex_tensor (X' _⦋0⦌) (X' _⦋0⦌)
  have := kanComplex_tensor (X _⦋0⦌) (X _⦋0⦌ ⊗ X _⦋0⦌)
  have := kanComplex_tensor (X' _⦋0⦌) (X' _⦋0⦌ ⊗ X' _⦋0⦌)
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  exact (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (hφ _) (isWeakEquivalence_id _)
    (isWeakEquivalence_tensorHom_of_kanComplex (hφ _)
      (isWeakEquivalence_tensorHom_of_kanComplex (hφ _) (hφ _))) _ _).bijective_mapπ₀

/-- An arrow between images of two points is the image of an arrow between the points. -/
theorem HoArrow.exists_lift (u : HoArrow X') {x y : (X _⦋0⦌) _⦋0⦌}
    (hs : u.src = (φ.app (op ⦋0⦌)).app (op ⦋0⦌) x)
    (ht : u.tgt = (φ.app (op ⦋0⦌)).app (op ⦋0⦌) y) :
    ∃ v : HoArrow X, v.src = x ∧ v.tgt = y ∧ v.map φ = u := by
  obtain ⟨a, b, c⟩ := u
  change a = _ at hs
  change b = _ at ht
  subst hs ht
  obtain ⟨c', rfl⟩ := (mapSpace.bijective_mapπ₀_map φ hX hX' hφ x y).2 c
  exact ⟨⟨x, y, c'⟩, rfl, rfl, rfl⟩

/-- Arrows with the same end points and the same image are equal. -/
theorem HoArrow.eq_of_map_eq {u v : HoArrow X} (hs : u.src = v.src) (ht : u.tgt = v.tgt)
    (h : u.map φ = v.map φ) : u = v := by
  obtain ⟨x, y, c⟩ := u
  obtain ⟨x', y', c'⟩ := v
  change x = x' at hs
  change y = y' at ht
  subst hs ht
  have h' := eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2
  obtain rfl : c = c' := (mapSpace.bijective_mapπ₀_map φ hX hX' hφ x y).1 h'
  rfl

/-- An arrow whose image is an identity and whose end points are `x` is the identity of `x`. -/
theorem HoArrow.eq_id_of_map {u : HoArrow X} {x : (X _⦋0⦌) _⦋0⦌} (hs : u.src = x)
    (ht : u.tgt = x) (h : u.map φ = HoArrow.id ((φ.app (op ⦋0⦌)).app (op ⦋0⦌) x)) :
    u = HoArrow.id x :=
  HoArrow.eq_of_map_eq φ hX hX' hφ hs ht (h.trans (HoArrow.map_id_arrow φ x).symm)

/-- A levelwise weak equivalence reflects composition of composable arrows. -/
theorem HoArrow.IsComposite.of_map {u v w : HoArrow X} (h₁ : u.tgt = v.src)
    (h₂ : w.src = u.src) (h₃ : w.tgt = v.tgt)
    (h : HoArrow.IsComposite (u.map φ) (v.map φ) (w.map φ)) : HoArrow.IsComposite u v w := by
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
  obtain ⟨s, hs⟩ := (compSpace.bijective_mapπ₀_map φ hX hX' hφ x y z).2 (SSet.π₀.mk t)
  obtain ⟨s, rfl⟩ := SSet.π₀.mk_surjective s
  rw [SSet.mapπ₀_mk] at hs
  refine ⟨x, y, z, a, b, c, ⟨s, ?_, ?_, ?_⟩, rfl, rfl, rfl⟩
  · refine (mapSpace.bijective_mapπ₀_map φ hX hX' hφ x y).1
      (((SSet.mapπ₀_mk _ _).trans ?_).trans (ht₁.trans (eq_of_heq e₁).symm))
    have := congrArg (SSet.mapπ₀ (compSpace.first X' _ _ _)) hs
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at this
    exact (congrArg SSet.π₀.mk
      (congrArg (fun f => f.app (op ⦋0⦌) s) (compSpace.map_first φ x y z)).symm).trans this
  · refine (mapSpace.bijective_mapπ₀_map φ hX hX' hφ y z).1
      (((SSet.mapπ₀_mk _ _).trans ?_).trans (ht₂.trans (eq_of_heq e₂).symm))
    have := congrArg (SSet.mapπ₀ (compSpace.second X' _ _ _)) hs
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at this
    exact (congrArg SSet.π₀.mk
      (congrArg (fun f => f.app (op ⦋0⦌) s) (compSpace.map_second φ x y z)).symm).trans this
  · refine (mapSpace.bijective_mapπ₀_map φ hX hX' hφ x z).1
      (((SSet.mapπ₀_mk _ _).trans ?_).trans (ht₃.trans (eq_of_heq e₃).symm))
    have := congrArg (SSet.mapπ₀ (compSpace.composite X' _ _ _)) hs
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at this
    exact (congrArg SSet.π₀.mk
      (congrArg (fun f => f.app (op ⦋0⦌) s) (compSpace.map_composite φ x y z)).symm).trans this

end Arrows

section Reflection

variable {Y Y' : SimplicialObject (SimplicialObject SSet.{u})} (φ : Y ⟶ Y')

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

/-- A levelwise weak equivalence of bisimplicial spaces with Kan levels reflects the 4-simplices
presenting adjunctions. -/
theorem AdmitsAdjoints.IsAdjunctionCell.of_map (hY : ∀ a b, SSet.KanComplex ((Y.obj a).obj b))
    (hY' : ∀ a b, SSet.KanComplex ((Y'.obj a).obj b))
    (hφ : ∀ a b, IsWeakEquivalence ((φ.app a).app b)) {ω : ((Y _⦋4⦌) _⦋0⦌) _⦋0⦌}
    (h : IsAdjunctionCell Y' (((φ.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω)) :
    IsAdjunctionCell Y ω := by
  refine (unitCounitCell_iff_adjunctionArrows ω).2 ?_
  obtain ⟨A', B', C', D', T₁, T₂, hAs, hAt, hBs, hBt, hCs, hCt, hDs, hDt, hTs, hTt, hT, hT', hA,
    hB, hC, hD, hu, hv, ⟨z₁, hz, hz'⟩, ⟨z₂, hw, hw'⟩⟩ :=
    (unitCounitCell_iff_adjunctionArrows _).1 h
  simp only [triangleOf_map] at hAs hAt hBs hBt hCs hCt hDs hDt hTs hTt
  simp only [edgeOf_map] at hA hB hC hD hz' hw'
  have k₁ := hY (op ⦋1⦌); have k₁' := hY' (op ⦋1⦌); have w₁ := hφ (op ⦋1⦌)
  have k₂ := hY (op ⦋2⦌); have k₂' := hY' (op ⦋2⦌); have w₂ := hφ (op ⦋2⦌)
  obtain ⟨A, Aa, Az, rfl⟩ := HoArrow.exists_lift _ k₂ k₂' w₂ A' hAs hAt
  obtain ⟨B, Ba, Bz, rfl⟩ := HoArrow.exists_lift _ k₂ k₂' w₂ B' hBs hBt
  obtain ⟨C, Ca, Cz, rfl⟩ := HoArrow.exists_lift _ k₂ k₂' w₂ C' hCs hCt
  obtain ⟨D, Da, Dz, rfl⟩ := HoArrow.exists_lift _ k₂ k₂' w₂ D' hDs hDt
  obtain ⟨T, Ta, Tz, rfl⟩ := HoArrow.exists_lift _ k₂ k₂' w₂ T₁ hTs hTt
  obtain ⟨T', Ua, Uz, rfl⟩ := HoArrow.exists_lift _ k₂ k₂' w₂ T₂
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
  rw [hδ] at hA hB hC hD
  simp only [hδ, hσ] at hu hv hz hw hz' hw'
  obtain ⟨z, za, zz, rfl⟩ := HoArrow.exists_lift _ k₁ k₁' w₁ z₁
    (x := edgeOf Y ω 3 4) (y := edgeOf Y ω 1 2)
    (by
      rw [hz.endpoints.2.1, HoArrow.src_map, HoArrow.src_map, Aa,
        δ_one_triangleOf ω (by decide) (by decide)])
    (by
      rw [hz.endpoints.2.2, HoArrow.tgt_map, HoArrow.tgt_map, Bz,
        δ_one_triangleOf ω (by decide) (by decide)])
  obtain ⟨w, wa, wz, rfl⟩ := HoArrow.exists_lift _ k₁ k₁' w₁ z₂
    (x := edgeOf Y ω 0 1) (y := edgeOf Y ω 2 3)
    (by
      rw [hw.endpoints.2.1, HoArrow.src_map, HoArrow.src_map, Ca,
        δ_one_triangleOf ω (by decide) (by decide)])
    (by
      rw [hw.endpoints.2.2, HoArrow.tgt_map, HoArrow.tgt_map, Dz,
        δ_one_triangleOf ω (by decide) (by decide)])
  rw [← HoArrow.map_id_arrow] at hz' hw'
  rw [HoArrow.src_map, ← HoArrow.map_id_arrow] at hT
  rw [HoArrow.tgt_map, ← HoArrow.map_id_arrow] at hT'
  refine ⟨A, B, C, D, T, T', Aa, Az, Ba, Bz, Ca, Cz, Da, Dz, Ta, Tz,
    HoArrow.IsComposite.of_map _ k₂ k₂' w₂ (Tz.trans Ua.symm)
      (HoArrow.src_id _) ((HoArrow.tgt_id _).trans (Ta.trans Uz.symm)) hT,
    HoArrow.IsComposite.of_map _ k₂ k₂' w₂ (Uz.trans Ta.symm)
      ((HoArrow.src_id _).trans (Tz.trans Ua.symm)) (HoArrow.tgt_id _) hT',
    HoArrow.eq_id_of_map _ k₁ k₁' w₁ ?_ ?_ hA, HoArrow.eq_id_of_map _ k₁ k₁' w₁ ?_ ?_ hB,
    HoArrow.eq_id_of_map _ k₁ k₁' w₁ ?_ ?_ hC, HoArrow.eq_id_of_map _ k₁ k₁' w₁ ?_ ?_ hD,
    HoArrow.IsComposite.of_map _ k₁ k₁' w₁ ?_ ?_ ?_ hu,
    HoArrow.IsComposite.of_map _ k₁ k₁' w₁ ?_ ?_ ?_ hv,
    ⟨z, HoArrow.IsComposite.of_map _ k₁ k₁' w₁ ?_ ?_ ?_ hz,
      HoArrow.IsComposite.of_map _ k₁ k₁' w₁ ?_ ?_ ?_ hz'⟩,
    ⟨w, HoArrow.IsComposite.of_map _ k₁ k₁' w₁ ?_ ?_ ?_ hw,
      HoArrow.IsComposite.of_map _ k₁ k₁' w₁ ?_ ?_ ?_ hw'⟩⟩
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

end Reflection

section Ends

variable {X X' : SimplicialObject SSet.{u}} (φ : X ⟶ X')
  (hX : ∀ m, SSet.KanComplex (X.obj m)) (hX' : ∀ m, SSet.KanComplex (X'.obj m))
  (hφ : ∀ m, IsWeakEquivalence (φ.app m))

include hX hX' hφ in
/-- A levelwise weak equivalence reflects invertible arrows. -/
theorem HoArrow.IsIso.of_map {u : HoArrow X} (h : (u.map φ).IsIso) : u.IsIso := by
  obtain ⟨⟨v, hv⟩, ⟨w, hw⟩⟩ := h
  constructor
  · obtain ⟨v, hs, ht, rfl⟩ := HoArrow.exists_lift φ hX hX' hφ v (x := u.tgt) (y := u.src)
      (hv.endpoints.1.symm.trans (HoArrow.tgt_map _ _))
      (hv.endpoints.2.2.symm.trans (HoArrow.src_map _ _))
    refine ⟨v, .of_map φ hX hX' hφ hs.symm (HoArrow.src_id _) ((HoArrow.tgt_id _).trans ht.symm) ?_⟩
    rwa [HoArrow.map_id_arrow, ← HoArrow.src_map]
  · obtain ⟨w, hs, ht, rfl⟩ := HoArrow.exists_lift φ hX hX' hφ w (x := u.tgt) (y := u.src)
      (hw.endpoints.2.1.symm.trans (HoArrow.tgt_map _ _))
      (hw.endpoints.1.trans (HoArrow.src_map _ _))
    refine ⟨w, .of_map φ hX hX' hφ ht ((HoArrow.src_id _).trans hs.symm) (HoArrow.tgt_id _) ?_⟩
    rwa [HoArrow.map_id_arrow, ← HoArrow.tgt_map]

include hX in
/-- The ends of an invertible arrow may be moved along paths. -/
theorem HoArrow.IsIso.exists_of_π₀_eq {u : HoArrow X} (h : u.IsIso) {x y : (X _⦋0⦌) _⦋0⦌}
    (hx : SSet.π₀.mk u.src = SSet.π₀.mk x) (hy : SSet.π₀.mk u.tgt = SSet.π₀.mk y) :
    ∃ v : HoArrow X, v.IsIso ∧ v.src = x ∧ v.tgt = y := by
  let P : SimplicialObject SSet.{u} := X ⋙ ihom Δ[1]
  let ev (i : Fin 2) : P ⟶ X :=
    { app := fun b => pathSpace.ev (X.obj b) i
      naturality := fun _ _ θ => pathSpace.map_ev (X.map θ) i }
  have hP : ∀ m, SSet.KanComplex (P.obj m) := fun m => have := hX m; kanComplex_pathSpace _
  have hev : ∀ i m, IsWeakEquivalence ((ev i).app m) := fun i m => by
    have := hX m
    exact isWeakEquivalence_pathSpace_ev _ i
  have lift : ∀ {a b : (X _⦋0⦌) _⦋0⦌}, SSet.π₀.mk a = SSet.π₀.mk b →
      ∃ γ : (P _⦋0⦌) _⦋0⦌, ((ev 0).app (op ⦋0⦌)).app (op ⦋0⦌) γ = a ∧
        ((ev 1).app (op ⦋0⦌)).app (op ⦋0⦌) γ = b := fun {a b} e => by
    have := hX (op ⦋0⦌)
    obtain ⟨c, h₀, h₁⟩ :=
      (pathSpace.exists_hom_iff_nonempty_edge a b).2 (nonempty_edge_of_π₀_mk_eq _ e)
    exact ⟨SSet.yonedaEquiv c, (SSet.yonedaEquiv_comp _ _).symm.trans
        ((congrArg SSet.yonedaEquiv h₀).trans (SSet.yonedaEquiv_const a)),
      (SSet.yonedaEquiv_comp _ _).symm.trans
        ((congrArg SSet.yonedaEquiv h₁).trans (SSet.yonedaEquiv_const b))⟩
  obtain ⟨γ, γ₀, γ₁⟩ := lift hx
  obtain ⟨δ, δ₀, δ₁⟩ := lift hy
  obtain ⟨v, hs, ht, rfl⟩ := HoArrow.exists_lift (ev 0) hP hX (hev 0) u γ₀.symm δ₀.symm
  refine ⟨v.map (ev 1), (HoArrow.IsIso.of_map (ev 0) hP hX (hev 0) h).map _, ?_, ?_⟩
  · rw [HoArrow.src_map, hs, γ₁]
  · rw [HoArrow.tgt_map, ht, δ₁]

end Ends

namespace Bridge

variable {Y Y' : SimplicialObject (SimplicialObject SSet.{u})} (φ : Y ⟶ Y')

/-- The bisimplicial space of paths in the levels of a bisimplicial space. -/
noncomputable def pathBisimplicial (Y : SimplicialObject (SimplicialObject SSet.{u})) :
    SimplicialObject (SimplicialObject SSet.{u}) :=
  Y ⋙ (Functor.whiskeringRight _ _ _).obj (ihom Δ[1])

/-- Evaluation of paths at an end point, as a map of bisimplicial spaces. -/
noncomputable def pathBisimplicial.ev (Y : SimplicialObject (SimplicialObject SSet.{u}))
    (i : Fin 2) : pathBisimplicial Y ⟶ Y where
  app a :=
    { app := fun b => pathSpace.ev ((Y.obj a).obj b) i
      naturality := fun _ _ θ => pathSpace.map_ev ((Y.obj a).map θ) i }
  naturality _ _ θ := by
    refine NatTrans.ext (funext fun b => ?_)
    exact pathSpace.map_ev ((Y.map θ).app b) i

/-- Whether a 4-simplex presents an adjunction only depends on its path component. -/
theorem isAdjunctionCell_of_π₀_eq (hY : ∀ a b, SSet.KanComplex ((Y.obj a).obj b))
    {ω ω' : ((Y _⦋4⦌) _⦋0⦌) _⦋0⦌} (h : SSet.π₀.mk ω = SSet.π₀.mk ω')
    (hω : AdmitsAdjoints.IsAdjunctionCell Y ω) : AdmitsAdjoints.IsAdjunctionCell Y ω' := by
  have := hY (op ⦋4⦌) (op ⦋0⦌)
  obtain ⟨c, h₀, h₁⟩ :=
    (pathSpace.exists_hom_iff_nonempty_edge ω ω').2 (nonempty_edge_of_π₀_mk_eq _ h)
  let γ : (((pathBisimplicial Y) _⦋4⦌) _⦋0⦌) _⦋0⦌ := SSet.yonedaEquiv c
  have e₀ : (((pathBisimplicial.ev Y 0).app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) γ = ω :=
    (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv h₀).trans (SSet.yonedaEquiv_const ω))
  have e₁ : (((pathBisimplicial.ev Y 1).app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) γ = ω' :=
    (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv h₁).trans (SSet.yonedaEquiv_const ω'))
  have kP : ∀ a b, SSet.KanComplex (((pathBisimplicial Y).obj a).obj b) := fun a b => by
    have := hY a b
    exact kanComplex_pathSpace _
  have hγ : AdmitsAdjoints.IsAdjunctionCell (pathBisimplicial Y) γ :=
    AdmitsAdjoints.IsAdjunctionCell.of_map (pathBisimplicial.ev Y 0) kP hY
      (fun a b => isWeakEquivalence_pathSpace_ev _ 0) (e₀ ▸ hω)
  exact e₁ ▸ UnitCounitCell.map (pathBisimplicial.ev Y 1) hγ

/-- Being an adjoint pair only depends on the path components of the two 1-morphisms. -/
theorem isAdjointPair_of_π₀_eq (hY : ∀ b, SSet.KanComplex ((Y _⦋1⦌).obj b))
    {l r l' r' : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌} (hl : SSet.π₀.mk l = SSet.π₀.mk l')
    (hr : SSet.π₀.mk r = SSet.π₀.mk r') (h : AdmitsAdjoints.IsAdjointPair Y l r) :
    AdmitsAdjoints.IsAdjointPair Y l' r' := by
  obtain ⟨ω, hω, ⟨e, he, rfl, ht⟩, ⟨e', he', rfl, ht'⟩⟩ := h
  exact ⟨ω, hω, he.exists_of_π₀_eq hY hl (congrArg _ ht),
    he'.exists_of_π₀_eq hY hr (congrArg _ ht')⟩

/-- A levelwise weak equivalence of bisimplicial spaces with Kan levels reflects adjoint pairs. -/
theorem isAdjointPair_of_map (hY : ∀ a b, SSet.KanComplex ((Y.obj a).obj b))
    (hY' : ∀ a b, SSet.KanComplex ((Y'.obj a).obj b))
    (hφ : ∀ a b, IsWeakEquivalence ((φ.app a).app b)) {l r : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌}
    (h : AdmitsAdjoints.IsAdjointPair Y' (((φ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) l)
      (((φ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) r)) :
    AdmitsAdjoints.IsAdjointPair Y l r := by
  obtain ⟨ω', hω', h₁, h₂⟩ := h
  obtain ⟨c, hc⟩ := (hφ (op ⦋4⦌) (op ⦋0⦌)).bijective_mapπ₀.2 (SSet.π₀.mk ω')
  obtain ⟨ω, rfl⟩ := SSet.π₀.mk_surjective c
  rw [SSet.mapπ₀_mk] at hc
  have key : ∀ {a b : Fin 5} {k : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌},
      (∃ e : HoArrow (Y' _⦋1⦌), e.IsIso ∧
        e.src = ((φ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) k ∧ e.tgt = edgeOf Y' ω' a b) →
      ∃ e : HoArrow (Y _⦋1⦌), e.IsIso ∧ e.src = k ∧ e.tgt = edgeOf Y ω a b := by
    rintro a b k ⟨e, he, hs, ht⟩
    have hedge := congrArg (SSet.mapπ₀
      ((Y'.map (SimplexCategory.mkOfLe a (a ⊔ b) le_sup_left).op).app (op ⦋0⦌))) hc.symm
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at hedge
    obtain ⟨e', he', hs', ht'⟩ := he.exists_of_π₀_eq (hY' _) (congrArg _ hs)
      ((congrArg _ ht).trans (hedge.trans (congrArg _ (edgeOf_map φ ω a b))))
    obtain ⟨e'', hs'', ht'', rfl⟩ :=
      HoArrow.exists_lift (φ.app (op ⦋1⦌)) (hY _) (hY' _) (hφ _) e' hs' ht'
    exact ⟨e'', he'.of_map _ (hY _) (hY' _) (hφ _), hs'', ht''⟩
  exact ⟨ω, AdmitsAdjoints.IsAdjunctionCell.of_map φ hY hY' hφ
    (isAdjunctionCell_of_π₀_eq hY' hc.symm hω'), key h₁, key h₂⟩

end Bridge

end HigherCat
