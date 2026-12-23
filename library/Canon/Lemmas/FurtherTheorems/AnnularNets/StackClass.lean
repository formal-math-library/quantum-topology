import Canon.Lemmas.FurtherTheorems.AnnularNets.Class
import Canon.Lemmas.FurtherTheorems.AnnularNets.Stack

/-!
# The morphism of a stack of nets on the annulus

Two radii cut a stack of nets into four rectangles, which may be glued in either order. So the
linear map from nets to the tube category carries a stack to the composite.

## Main results

* `FurtherTheorems.AnnularNets.hGlue_vGlue`: the values of four squares.
* `FurtherTheorems.AnnularNets.IsStack.toTube_eq`: the morphism of a stack.
-/

namespace FurtherTheorems.AnnularNets

open CategoryTheory MonoidalCategory Autonomous Set Topology
open BordismPresentation.StringNet BordismPresentation.StringNets

universe w v u

section Grid

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {b₁ b₂ N N' T₁ T₂ l r B₁ B₂ M M' t₁ t₂ l' r' : List (C × Bool)}

/-- **Four squares**: first one above the other or first side by side. -/
theorem hGlue_vGlue (e₁ : B₁ = oppositeLine T₁) (e₂ : B₂ = oppositeLine T₂)
    (eN : N' = oppositeLine N) (eM : M' = oppositeLine M) (e : M' ++ N' = oppositeLine (N ++ M))
    (e' : B₁ ++ B₂ = oppositeLine (T₂ ++ T₁))
    (c₁ : 𝟙_ C ⟶ lineObj (b₁ ++ (N ++ (T₁ ++ l)))) (c₂ : 𝟙_ C ⟶ lineObj (b₂ ++ (r ++ (T₂ ++ N'))))
    (d₁ : 𝟙_ C ⟶ lineObj (B₁ ++ (M ++ (t₁ ++ l'))))
    (d₂ : 𝟙_ C ⟶ lineObj (B₂ ++ (r' ++ (t₂ ++ M')))) :
    hGlue e (vGlue e₁ c₁ d₁) (vGlue e₂ c₂ d₂) = vGlue e' (hGlue eN c₁ c₂) (hGlue eM d₁ d₂) := by
  obtain ⟨X, rfl⟩ : ∃ X, l = oppositeLine X := ⟨_, revFlip_oppositeLine l⟩
  obtain ⟨X', rfl⟩ : ∃ X, l' = oppositeLine X := ⟨_, revFlip_oppositeLine l'⟩
  obtain ⟨V₁, rfl⟩ : ∃ X, t₁ = oppositeLine X := ⟨_, revFlip_oppositeLine t₁⟩
  obtain ⟨V₂, rfl⟩ : ∃ X, t₂ = oppositeLine X := ⟨_, revFlip_oppositeLine t₂⟩
  obtain rfl : T₁ = oppositeLine B₁ := by rw [e₁]; exact revFlip_oppositeLine T₁
  obtain rfl : T₂ = oppositeLine B₂ := by rw [e₂]; exact revFlip_oppositeLine T₂
  subst eN eM
  refine squareHom_injective (X := X ++ X') (V := V₁ ++ V₂) (W := b₁ ++ b₂) (Y := r ++ r')
    (by simp [oppositeLine_append]) ?_
  rw [squareHom_hGlue e (N := b₁ ++ ((N ++ M) ++ V₂)), squareHom_vGlue e₁ (N := X ++ (B₁ ++ M)),
    squareHom_vGlue e₂ (N := N ++ (B₂ ++ r')), squareHom_vGlue e' (N := X ++ ((B₁ ++ B₂) ++ r')),
    squareHom_hGlue rfl (N := B₁ ++ (M ++ V₂)), squareHom_hGlue rfl (N := b₁ ++ (N ++ B₂))]
  · rw [inWord_of_comp, inWord_of_comp, inWord_of_comp, inWord_of_comp, Category.assoc,
      Category.assoc, inWord_nest, inWord_nest, inWord_nest, inWord_nest, inWord_nest, inWord_nest,
      inWord_nest, inWord_nest, inWord_swap_assoc ([] ++ []) ([] ++ []) [] (by simp) (by simp)]
    refine eq_of_heq (inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ (inWord_comp_heq _ _ ?_ ?_ ?_ ?_
      ?_ _ _ _ _ _ (inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ (inWord_heq _ _ ?_ ?_ ?_ ?_
        _ _ _ _ _)))) <;> simp
  all_goals simp [oppositeLine_append]

variable (k : Type w) [CommRing k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {V₁ V₂ V₃ : List (C × Bool)}

/-- **Stacking**: the class of four columns, two above the others. -/
theorem cutClass_grid (e₁ : B₁ = oppositeLine T₁) (e₂ : B₂ = oppositeLine T₂)
    (eN : N' = oppositeLine N) (eM : M' = oppositeLine M) (e : M' ++ N' = oppositeLine (N ++ M))
    (eV : B₁ ++ B₂ = V₂) (eW : b₁ ++ b₂ = V₃)
    (h₁ : (B₁ ++ B₂) ++ (r' ++ ((t₂ ++ t₁) ++ l')) = (V₂ ++ r') ++ oppositeLine (r' ++ V₁))
    (h₂ : (b₁ ++ b₂) ++ (r ++ ((T₂ ++ T₁) ++ l)) = (V₃ ++ r) ++ oppositeLine (r ++ V₂))
    (h : (b₁ ++ b₂) ++ ((r ++ r') ++ ((t₂ ++ t₁) ++ (l' ++ l))) =
      (V₃ ++ (r ++ r')) ++ oppositeLine ((r ++ r') ++ V₁))
    (c₁ : 𝟙_ C ⟶ lineObj (b₁ ++ (N ++ (T₁ ++ l)))) (c₂ : 𝟙_ C ⟶ lineObj (b₂ ++ (r ++ (T₂ ++ N'))))
    (d₁ : 𝟙_ C ⟶ lineObj (B₁ ++ (M ++ (t₁ ++ l'))))
    (d₂ : 𝟙_ C ⟶ lineObj (B₂ ++ (r' ++ (t₂ ++ M')))) :
    cutClass k (r ++ r') V₁ V₃ h (hGlue e (vGlue e₁ c₁ d₁) (vGlue e₂ c₂ d₂)) =
      TensorCat.Tube.comp k _ _ _ (cutClass k r' V₁ V₂ h₁ (hGlue eM d₁ d₂))
        (cutClass k r V₂ V₃ h₂ (hGlue eN c₁ c₂)) := by
  subst eV eW
  rw [hGlue_vGlue e₁ e₂ eN eM e (by rw [e₁, e₂, oppositeLine_append]), cutClass_vGlue]

end Grid

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] {V₁ V₂ V₃ : CirclePoints C} {G₁ : Net V₁ V₂} {G₂ : Net V₂ V₃} {G : Net V₁ V₃}

/-- A net whose columns in the upper and in the lower half have the values of two nets goes to the
composite. -/
theorem toTube_eq_of_rows (hC : IsUnitCentral C)
    (hu : ∀ {a b : ℝ}, a < b → b < a + 1 → (∃ Q, IsPart V₁.points a b Q) →
      (∃ Q, IsPart V₂.points a b Q) → ∀ {w r t l : List (C × Bool)}
        {c : 𝟙_ C ⟶ lineObj (w ++ (r ++ (t ++ l)))},
        IsSquareValue G₁.toGraphData (patch a b 0 1) w r t l c →
          IsSquareValue G.toGraphData (patch a b (1 / 2) 1) w r t l c)
    (hl : ∀ {a b : ℝ}, a < b → b < a + 1 → (∃ Q, IsPart V₂.points a b Q) →
      (∃ Q, IsPart V₃.points a b Q) → ∀ {w r t l : List (C × Bool)}
        {c : 𝟙_ C ⟶ lineObj (w ++ (r ++ (t ++ l)))},
        IsSquareValue G₂.toGraphData (patch a b 0 1) w r t l c →
          IsSquareValue G.toGraphData (patch a b 0 (1 / 2)) w r t l c) :
    toTube k hC (NetHom.mk k G) = TensorCat.Tube.comp k _ _ _ (toTube k hC (NetHom.mk k G₁))
      (toTube k hC (NetHom.mk k G₂)) := by
  obtain ⟨β₁, hβ₁⟩ := exists_isBase V₁ V₂
  obtain ⟨β₂, hβ₂⟩ := exists_isBase V₂ V₃
  obtain ⟨β, h0, hβ⟩ := exists_between (lt_min hβ₁.pos hβ₂.pos)
  obtain ⟨h1, h2⟩ := lt_min_iff.1 hβ
  replace hβ₁ := hβ₁.of_lt h0 h1
  replace hβ₂ := hβ₂.of_lt h0 h2
  have hβ1 := hβ₁.lt_one
  obtain ⟨B₁, hB₁, k₁⟩ := G₁.exists_cut hC le_rfl (show 0 < β / 3 by linarith)
    (show β / 3 < 2 * β / 3 by linarith) (by linarith) hβ₁
  obtain ⟨B₂, hB₂, k₂⟩ := G₂.exists_cut hC le_rfl (show 0 < β / 3 by linarith)
    (show β / 3 < 2 * β / 3 by linarith) (by linarith) hβ₂
  obtain ⟨a, ha, haB⟩ := ((Ioo_infinite (show 0 < β / 3 by linarith)).sdiff
    (hB₁.union hB₂)).nonempty
  obtain ⟨b, hb, hbB⟩ := ((Ioo_infinite (show 2 * β / 3 < β by linarith)).sdiff
    (hB₁.union hB₂)).nonempty
  simp only [mem_union, not_or] at haB hbB
  obtain ⟨K₁⟩ := k₁ a b haB.1 hbB.1 ha hb
  obtain ⟨K₂⟩ := k₂ a b haB.2 hbB.2 ha hb
  have hab : a < b := by linarith [ha.2, hb.1]
  have hb1 : b < a + 1 := by linarith [ha.1, hb.2]
  have haβ : a < β := by linarith [ha.2]
  have ha₁ := hβ₁.of_lt ha.1 haβ
  have ha₂ := hβ₂.of_lt ha.1 haβ
  have left : ∀ P : CirclePoints C, (∀ x ∈ P.points, β < x.1) → ∃ Q, IsPart P.points a b Q :=
    fun P hP => ⟨_, isPart_nil ha.1 fun x hx => hb.2.trans (hP x hx)⟩
  have right : ∀ P : CirclePoints C, (∀ x ∈ P.points, β < x.1) → ∃ Q, IsPart P.points b (a + 1) Q :=
    fun P hP => ⟨_, isPart_after ha.1 (fun x hx => haβ.trans (hP x hx)) hab
      fun x hx => (hb.2.trans (hP x hx)).ne'⟩
  obtain ⟨e₁, R₁⟩ := IsSquareValue.vcomp_rectMap G.toColouredGraph
    (isEmbeddedDisc_patch (U := univ) hab hb1 one_pos fun _ _ _ _ => trivial) (p := 1 / 2)
    (by norm_num) (hl hab hb1 (left V₂ hβ₂.top) (left V₃ hβ₂.bottom) K₂.isValue₁)
    (hu hab hb1 (left V₁ hβ₁.top) (left V₂ hβ₂.top) K₁.isValue₁)
  obtain ⟨e₂, R₂⟩ := IsSquareValue.vcomp_rectMap G.toColouredGraph
    (isEmbeddedDisc_patch (U := univ) hb1 (by linarith) one_pos fun _ _ _ _ => trivial) (p := 1 / 2)
    (by norm_num) (hl hb1 (by linarith) (right V₂ hβ₂.top) (right V₃ hβ₂.bottom) K₂.isValue₂)
    (hu hb1 (by linarith) (right V₁ hβ₁.top) (right V₂ hβ₂.top) K₁.isValue₂)
  obtain ⟨eM, h, e⟩ := toTube_mk_of_values k hC G ⟨ha₁.pos, ha₁.lt_one, ha₁.top, ha₂.bottom⟩ hab hb1
    R₁ R₂
  rw [e, toTube_mk hC G₁ ⟨a, b, K₁, ha₁, hab, hb1, rfl⟩,
    toTube_mk hC G₂ ⟨a, b, K₂, ha₂, hab, hb1, rfl⟩]
  exact cutClass_grid k e₁ e₂ K₂.eq_M K₁.eq_M eM K₁.eq_W K₂.eq_W K₁.lines K₂.lines h K₂.c₁ K₂.c₂
    K₁.c₁ K₁.c₂

/-- **A stack of nets goes to the composite.** -/
theorem IsStack.toTube_eq (hC : IsUnitCentral C) (H : IsStack G₁ G₂ G) :
    toTube k hC (NetHom.mk k G) = TensorCat.Tube.comp k _ _ _ (toTube k hC (NetHom.mk k G₁))
      (toTube k hC (NetHom.mk k G₂)) :=
  toTube_eq_of_rows k hC (fun hab _ _ _ => H.upper hab) fun hab _ _ _ => H.lower hab

end FurtherTheorems.AnnularNets
