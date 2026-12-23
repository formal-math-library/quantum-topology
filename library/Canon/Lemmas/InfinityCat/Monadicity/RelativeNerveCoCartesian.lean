/-
The last values of coCartesian edges of a relative nerve.
-/
import Canon.Lemmas.InfinityCat.CatColimits.InvertingMaps
import Canon.Lemmas.InfinityCat.CatElements.TransportEdges
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveFibre

/-!
# The coCartesian edges of a relative nerve

An edge of the relative nerve of a diagram of quasicategories is coCartesian for the projection
exactly when its last value is invertible: a coCartesian edge and the pushed edge with the same
start differ by a coCartesian edge over a degenerate one, and composing with that gives a
degenerate value (compare Lurie, *Higher topos theory*, Proposition 3.2.5.21).

## Main results

* `InfinityCat.Monadicity.map_lastValue`: last values of faces.
* `InfinityCat.Monadicity.isInvertibleEdge_lastValue`: coCartesian edges have invertible last
  values.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.Monadicity

open Export (RelativeNerveSimplex relativeNerve)

noncomputable section

variable {I : Type u} [SmallCategory I] {F : I ⥤ SSet.{u}}

/-- The last value at the last object is the last component. -/
theorem lastValue_rfl {k : SimplexCategory} (s : RelativeNerveSimplex F k) :
    lastValue s rfl = s.family k (𝟙 k) := by
  rw [lastValue, eqToHom_refl, F.map_id]
  rfl

/-- The last value restricts to the last value of the face pushed along the transition. -/
theorem map_lastValue {n k : SimplexCategory} (s : RelativeNerveSimplex F n) (ψ : k ⟶ n)
    {i j : I} (h : s.chain.obj (Fin.last n.len) = i)
    (h' : s.chain.obj (ψ.toOrderHom (Fin.last k.len)) = j) :
    (F.obj i).map ψ.op (lastValue s h) =
      (F.map (eqToHom h'.symm ≫ s.chain.map (homOfLE (Fin.le_last _)) ≫ eqToHom h)).app (op k)
        (lastValue (show RelativeNerveSimplex F k from (relativeNerve F).map ψ.op s) h') := by
  subst h h'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rw [lastValue_rfl]
  erw [lastValue_rfl]
  refine (s.compat n k ψ (𝟙 n)).symm.trans ?_
  have key : ∀ (θ : k ⟶ n), θ = 𝟙 k ≫ ψ → ∀ (le : θ.toOrderHom (Fin.last k.len) ≤ Fin.last n.len)
      (le' : ψ.toOrderHom (Fin.last k.len) ≤ Fin.last n.len),
      (F.map (s.chain.map (homOfLE le))).app (op k) (s.family k θ) =
        (F.map (s.chain.map (homOfLE le'))).app (op k) (s.family k (𝟙 k ≫ ψ)) := by
    rintro θ rfl le le'
    rfl
  exact key _ ((Category.comp_id ψ).trans (Category.id_comp ψ).symm) _ _

/-- Last values of equal simplices. -/
theorem lastValue_eq_of_eq {k : SimplexCategory} {s t : RelativeNerveSimplex F k} (e : s = t) {i : I}
    (h : s.chain.obj (Fin.last k.len) = i) :
    lastValue s h = lastValue t (e ▸ h) := by
  subst e
  rfl

/-- Invertibility of the last value does not depend on the equality to the last object. -/
theorem isInvertibleEdge_lastValue_congr {s : RelativeNerveSimplex F ⦋1⦌} {i j : I}
    (h : s.chain.obj (Fin.last 1) = i) (h' : s.chain.obj (Fin.last 1) = j)
    (hs : (F.obj i).IsInvertibleEdge (lastValue s h)) :
    (F.obj j).IsInvertibleEdge (lastValue s h') := by
  subst h h'
  exact hs

variable (hF : ∀ i, Quasicategory (F.obj i))
include hF

/-- A coCartesian edge has a coCartesian edge over a degenerate one after it, such that the
composite of their last values is degenerate. -/
theorem exists_right_inverse_lastValue {e : (relativeNerve F) _⦋1⦌}
    (he : IsCoCartesianEdge (Export.relativeNerve.proj F) e) {Y : I}
    (hY : (show RelativeNerveSimplex F ⦋1⦌ from e).chain.obj (Fin.last 1) = Y) :
    ∃ (w : (relativeNerve F) _⦋1⦌) (hw : (show RelativeNerveSimplex F ⦋1⦌ from w).chain.obj
        (Fin.last 1) = Y) (V : (F.obj Y) _⦋2⦌),
      IsCoCartesianEdge (Export.relativeNerve.proj F) w ∧
      (F.obj Y).δ 2 V = lastValue (show RelativeNerveSimplex F ⦋1⦌ from e) hY ∧
      (F.obj Y).δ 0 V = lastValue (show RelativeNerveSimplex F ⦋1⦌ from w) hw ∧
      (F.obj Y).IsInvertibleEdge ((F.obj Y).δ 1 V) := by
  let c : ComposableArrows I 1 := (show RelativeNerveSimplex F ⦋1⦌ from e).chain
  let x : (relativeNerve F) _⦋0⦌ := (relativeNerve F).δ 1 e
  have hx : x ∈ (fibre (Export.relativeNerve.proj F ≫ 𝟙 (nerve I))
      ((𝟙 (nerve I) : nerve I ⟶ _).app _ (objVertex (c.obj 0)))).obj (op ⦋0⦌) :=
    (vertex_mem_fibre_iff _ _ _).2 (ComposableArrows.ext₀ rfl)
  let z := (fibreValueIso F (𝟙 (nerve I)) (c.obj 0)).inv.app _ ⟨x, hx⟩
  have hz : (valueIncl F (c.obj 0)).app _ z = x :=
    congrArg Subtype.val (congr($(NatTrans.congr_app
      (fibreValueIso F (𝟙 (nerve I)) (c.obj 0)).inv_hom_id _)
      (⟨x, hx⟩ : (fibre (Export.relativeNerve.proj F ≫ 𝟙 (nerve I))
        ((𝟙 (nerve I) : nerve I ⟶ _).app _ (objVertex (c.obj 0))) : SSet.{u}) _⦋0⦌)))
  let f : c.obj 0 ⟶ c.obj 1 := c.hom
  let e₀ : (relativeNerve F) _⦋1⦌ := yonedaEquiv (lift (const z) (𝟙 Δ[1]) ≫ pushHom F f)
  have hp₀ : (Export.relativeNerve.proj F).app _ e₀ =
      (Export.relativeNerve.proj F).app _ e := by
    rw [← yonedaEquiv_comp, Category.assoc, pushHom_proj, lift_snd_assoc, Category.id_comp,
      Equiv.apply_symm_apply]
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  have hs₀ : (relativeNerve F).δ 1 e₀ = (relativeNerve F).δ 1 e := by
    refine (δ_one_component _ _).trans ?_
    rw [ι₀_pushHom]
    exact hz
  obtain ⟨t, h₂, h₁, ht⟩ := he.exists_two_simplex e₀ hs₀
    ((nerve I).σ 1 ((Export.relativeNerve.proj F).app _ e))
    (δ_comp_σ_succ_apply 1 _)
    ((δ_comp_σ_self_apply 1 _).trans hp₀.symm)
  let s : RelativeNerveSimplex F ⦋2⦌ := t
  have hs : s.chain.obj (Fin.last 2) = Y :=
    (congrArg (fun d : ComposableArrows I 2 => d.obj (Fin.last 2)) ht).trans hY
  have face : ∀ (i : Fin 3), (SimplexCategory.δ i).toOrderHom (Fin.last 1) = Fin.last 2 ∨
      i = 2 → ∃ h : (show RelativeNerveSimplex F ⦋1⦌ from (relativeNerve F).δ i t).chain.obj
        (Fin.last 1) = Y,
      (F.obj Y).δ i (lastValue s hs) =
        lastValue (show RelativeNerveSimplex F ⦋1⦌ from (relativeNerve F).δ i t) h := by
    intro i hi
    let d : ComposableArrows I 2 :=
      (nerve I).σ 1 ((Export.relativeNerve.proj F).app _ e)
    have hd : s.chain = d := ht
    obtain ⟨j, hj⟩ : ∃ j, j = (SimplexCategory.δ i).toOrderHom (Fin.last 1) := ⟨_, rfl⟩
    have hiso : ∀ (d' : ComposableArrows I 2), d' = d → ∃ h : d'.obj j = d'.obj (Fin.last 2),
        d'.map (homOfLE (Fin.le_last j)) = eqToHom h := by
      rintro _ rfl
      rcases hi with hi | rfl
      · rw [hi] at hj
        subst hj
        exact ⟨rfl, (congrArg d.map (Subsingleton.elim _ (𝟙 _))).trans (d.map_id _)⟩
      · subst hj
        exact ⟨rfl, (show RelativeNerveSimplex F ⦋1⦌ from e).chain.map_id 1⟩
    obtain ⟨hij, hmap⟩ := hiso _ hd
    subst hj
    refine ⟨hij.trans hs, (map_lastValue s (SimplexCategory.δ i) hs (hij.trans hs)).trans ?_⟩
    rw [hmap]
    simp only [eqToHom_trans, eqToHom_refl, F.map_id]
    rfl
  obtain ⟨ha, ha'⟩ := face 2 (Or.inr rfl)
  obtain ⟨hb, hb'⟩ := face 1 (Or.inl rfl)
  obtain ⟨hw, hw'⟩ := face 0 (Or.inl rfl)
  have hY₀ : (show RelativeNerveSimplex F ⦋1⦌ from e₀).chain.obj (Fin.last 1) = Y :=
    (congrArg (fun d : ComposableArrows I 1 => d.obj (Fin.last 1)) hp₀).trans hY
  have hI : Quasicategory (nerve I) := inferInstance
  refine ⟨(relativeNerve F).δ 0 t, hw, lastValue s hs,
    IsCoCartesianEdge.second_of_triangle (innerFibration_proj F hF) t (by rw [h₂]; exact he)
      (by rw [h₁]; exact isCoCartesianEdge_pushHom f hF z), ?_, hw', ?_⟩
  · exact ha'.trans (lastValue_eq_of_eq h₂ ha)
  · rw [hb', lastValue_eq_of_eq h₁ hb]
    refine isInvertibleEdge_lastValue_congr rfl _ ?_
    rw [lastValue_pushHom]
    exact ⟨(Edge.InvStruct.invStructId _).ofEq rfl⟩

/-- A coCartesian edge of the relative nerve has an invertible last value. -/
theorem isInvertibleEdge_lastValue {e : (relativeNerve F) _⦋1⦌}
    (he : IsCoCartesianEdge (Export.relativeNerve.proj F) e) {Y : I}
    (hY : (show RelativeNerveSimplex F ⦋1⦌ from e).chain.obj (Fin.last 1) = Y) :
    (F.obj Y).IsInvertibleEdge (lastValue (show RelativeNerveSimplex F ⦋1⦌ from e) hY) := by
  have := hF Y
  obtain ⟨w, hw, V, hco, h₂, h₀, h₁⟩ := exists_right_inverse_lastValue hF he hY
  obtain ⟨w', hw', V', -, h₂', -, h₁'⟩ := exists_right_inverse_lastValue hF hco hw
  have h := isInvertibleEdge_of_two_triangles V' V (h₂'.trans h₀.symm) h₁' h₁
  rw [← h₂]
  exact (isInvertibleEdge_δ_two_iff V h).2 h₁

end

end InfinityCat.Monadicity
