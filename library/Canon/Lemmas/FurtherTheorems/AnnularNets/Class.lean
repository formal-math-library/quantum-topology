import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Final
import Canon.Lemmas.FurtherTheorems.AnnularNets.Reading
import Canon.Lemmas.FurtherTheorems.AnnularNets.SquareLinear

/-!
# The morphism of a net on the annulus

The class of a net cut along two radii kills the null combinations of the discs in the open annulus.
So it is a linear map from the space of nets to the morphisms of the tube category.

## Main definitions and results

* `FurtherTheorems.AnnularNets.HasClass`: the class of a graph for some radii.
* `FurtherTheorems.AnnularNets.exists_killsNullGraphs`: it kills the null combinations.
* `FurtherTheorems.AnnularNets.toTube`: the linear map.
* `FurtherTheorems.AnnularNets.toTube_mk_of_values`: its value on a net from any two radii.
-/

namespace FurtherTheorems.AnnularNets

open CategoryTheory MonoidalCategory Autonomous Set Topology
open BordismPresentation.StringNet BordismPresentation.StringNets

universe w v u

section Linear

variable (k : Type w) [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] {M M' b₁ b₂ t₁ t₂ l r V W : List (C × Bool)}

/-- The class of two columns is linear in the value of the second one. -/
theorem exists_linear_cutClass (eM : M' = oppositeLine M)
    (h : (b₁ ++ b₂) ++ (r ++ ((t₂ ++ t₁) ++ l)) = (W ++ r) ++ oppositeLine (r ++ V))
    (c₁ : 𝟙_ C ⟶ lineObj (b₁ ++ (M ++ (t₁ ++ l)))) :
    ∃ f : (𝟙_ C ⟶ lineObj (b₂ ++ (r ++ (t₂ ++ M')))) →ₗ[k]
        TensorCat.Tube.Hom k (lineObj V) (lineObj W),
      ∀ c₂, f c₂ = cutClass k r V W h (hGlue eM c₁ c₂) := by
  let g : (𝟙_ C ⟶ lineObj (b₂ ++ (r ++ (t₂ ++ M')))) →ₗ[k]
      (𝟙_ C ⟶ lineObj ((b₁ ++ b₂) ++ (r ++ ((t₂ ++ t₁) ++ l)))) :=
    { toFun := hGlue eM c₁
      map_add' := fun c c' => by
        rw [hGlue, LetterPairing.turn_add, LetterPairing.bend_add, inWord_add, Preadditive.comp_add]
        rfl
      map_smul' := fun x c => by
        rw [hGlue, LetterPairing.turn_smul, LetterPairing.bend_smul, inWord_smul, Linear.comp_smul]
        rfl }
  exact ⟨TensorCat.Tube.mk k (lineObj r) ∘ₗ Linear.leftComp k _ (appIso lineLetter r V).inv ∘ₗ
    Linear.rightComp k _ (appIso lineLetter W r).hom ∘ₗ (squareEquiv k r V W r h).toLinearMap ∘ₗ g,
    fun c₂ => rfl⟩

end Linear

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {V W : CirclePoints C} {a b : ℝ}

omit [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] in
/-- The radii before one that is before all boundary points. -/
theorem IsBase.of_lt {β : ℝ} (hβ : IsBase V W β) (h0 : 0 < a) (h : a < β) : IsBase V W a :=
  ⟨h0, h.trans hβ.lt_one, fun x hx => h.trans (hβ.top x hx), fun x hx => h.trans (hβ.bottom x hx)⟩

/-- **Radii that cut a net.** -/
theorem Net.exists_cut (hC : IsUnitCentral C) (G : Net V W) {α μ ν β : ℝ} (h0 : 0 ≤ α) (hμ : α < μ)
    (hμν : μ < ν) (hν : ν < β) (hβ : IsBase V W β) : ∃ B : Set ℝ, B.Finite ∧ ∀ a b, a ∉ B → b ∉ B →
      a ∈ Ioo α μ → b ∈ Ioo ν β →
        Nonempty (Cut G.toGraphData (downLine V.points) (downLine W.points) a b) := by
  obtain ⟨B₁, hB₁, h₁⟩ := G.exists_column (show α < β by linarith) (by linarith [hβ.lt_one])
  obtain ⟨B₂, hB₂, h₂⟩ := G.exists_column (show ν < μ + 1 by linarith [hβ.lt_one]) (by linarith)
  refine ⟨B₁ ∪ B₂ ∪ (fun x => x - 1) '' B₂, (hB₁.union hB₂).union (hB₂.image _),
    fun a b ha hb ⟨hαa, haμ⟩ ⟨hνb, hbβ⟩ => ?_⟩
  simp only [mem_union, not_or] at ha hb
  have hba : IsBase V W a := hβ.of_lt (by linarith) (by linarith)
  have hV : ∀ x ∈ V.points, b < x.1 := fun x hx => hbβ.trans (hβ.top x hx)
  have hW : ∀ x ∈ W.points, b < x.1 := fun x hx => hbβ.trans (hβ.bottom x hx)
  have hab : a < b := by linarith
  have hb1 : b < a + 1 := by linarith [hβ.lt_one]
  obtain ⟨_, _, _, H₁⟩ := h₁ a b ha.1.1 hb.1.1 hαa hab hbβ (isPart_nil hba.pos hV)
    (isPart_nil hba.pos hW)
  obtain ⟨_, _, _, H₂⟩ := h₂ b (a + 1) hb.1.2 (fun h => ha.2 ⟨_, h, by ring⟩) hνb hb1 (by linarith)
    (isPart_after hba.pos hba.top hab fun x hx => (hV x hx).ne')
    (isPart_after hba.pos hba.bottom hab fun x hx => (hW x hx).ne')
  obtain ⟨e₁, e₂, e₃, e₄⟩ := G.two_columns hC hba hab hb1 H₁ H₂
  exact ⟨⟨_, _, _, _, _, _, _, _, _, _, H₁, H₂, e₁, e₂, e₃, e₄⟩⟩

omit [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] in
variable (V W) in
/-- There are radii before all boundary points. -/
theorem exists_isBase : ∃ β, IsBase V W β := by
  have h : ∀ P : CirclePoints C, ∀ᶠ m in 𝓝[>] (0 : ℝ), ∀ x ∈ P.points, m < x.1 := fun P =>
    (Filter.eventually_all_finite P.points.finite_toSet).2 fun x hx =>
      Filter.mem_of_superset (Ioo_mem_nhdsGT (P.mem x hx).1) fun _ h => h.2
  obtain ⟨m, h1, h2, h3⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT one_pos)
    ((h V).and (h W))).exists
  exact ⟨m, h1.1, h1.2, h2, h3⟩

/-- The inner points of a rectangle. -/
theorem proj_mem_patch {a b s t x y : ℝ} (hx : x ∈ Ioo a b) (hy : y ∈ Ioo s t) :
    proj ⟨x, y⟩ ∈ patch a b s t '' openUnitSquare := by
  have hab : 0 < b - a := by linarith [hx.1, hx.2]
  have hst : 0 < t - s := by linarith [hy.1, hy.2]
  refine ⟨⟨(x - a) / (b - a), (y - s) / (t - s)⟩, ⟨⟨div_pos (by linarith [hx.1]) hab,
    (div_lt_one hab).2 (by linarith [hx.2])⟩, div_pos (by linarith [hy.1]) hst,
    (div_lt_one hst).2 (by linarith [hy.2])⟩, ?_⟩
  rw [patch_apply]
  congr 1
  apply Complex.ext <;> simp only
  · rw [mul_div_cancel₀ _ hab.ne']
    ring
  · rw [mul_div_cancel₀ _ hst.ne']
    ring

omit [PivotalCategoryB C] in
/-- What agrees with a net off a compact part of the open annulus is a net. -/
theorem Net.exists_of_agreeOutside (N : Net V W) (G : ColouredGraph C orientation univ)
    {K : Set Cylinder} (hK : IsCompact K) (hK' : ∀ x ∈ K, height x ∈ Ioo 0 1)
    (h : G.AgreeOutside N.toGraphData K) : ∃ N' : Net V W, N'.toColouredGraph = G := by
  obtain ⟨ε, hε, ha⟩ := N.agree
  obtain ⟨δ, hδ, hKδ⟩ : ∃ δ > 0, ∀ x ∈ K, height x ∈ Icc δ (1 - δ) := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, fun x hx => absurd hx (notMem_empty x)⟩
    have hc : ContinuousOn height K := continuous_snd.continuousOn
    obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hne hc
    obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn hne hc
    refine ⟨min (height x) (1 - height y), lt_min (hK' x hx).1 (by linarith [(hK' y hy).2]),
      fun z hz => ⟨(min_le_left _ _).trans (hmin hz), ?_⟩⟩
    have h1 := min_le_right (height x) (1 - height y)
    have h2 : height z ≤ height y := hmax hz
    linarith
  refine ⟨⟨G, min ε δ, lt_min hε hδ, AgreeOutside.trans (agreeOutside_mono (fun x hx => ?_) h)
    (agreeOutside_mono (fun x hx => ?_) ha)⟩, rfl⟩
  · exact ⟨(min_le_right _ _).trans (hKδ x hx).1, by linarith [(hKδ x hx).2, min_le_right ε δ]⟩
  · exact ⟨(min_le_left _ _).trans hx.1, by linarith [hx.2, min_le_left ε δ]⟩

section Class

variable (k : Type w) [CommRing k] [Linear k C]

/-- The graph has the class `x` for some radii. -/
def HasClass (G : GraphData C Cylinder) (V W : CirclePoints C)
    (x : TensorCat.Tube.Hom k (lineObj (downLine V.points)) (lineObj (downLine W.points))) : Prop :=
  ∃ (a b : ℝ) (K : Cut G (downLine V.points) (downLine W.points) a b),
    IsBase V W a ∧ a < b ∧ b < a + 1 ∧ K.cls k = x

variable {k} in
/-- **The class of a net is unique.** -/
theorem HasClass.eq (hC : IsUnitCentral C) (G : Net V W)
    {x y : TensorCat.Tube.Hom k (lineObj (downLine V.points)) (lineObj (downLine W.points))}
    (hx : HasClass k G.toGraphData V W x) (hy : HasClass k G.toGraphData V W y) : x = y := by
  obtain ⟨a, b, K, ha, hab, hb, rfl⟩ := hx
  obtain ⟨a', b', K', ha', hab', hb', rfl⟩ := hy
  exact G.cls_eq k hC ha ha' hab hb hab' hb' K K'

/-- **Every net has a class.** -/
theorem Net.exists_hasClass (hC : IsUnitCentral C) (G : Net V W) :
    ∃ x, HasClass k G.toGraphData V W x := by
  obtain ⟨β, hβ⟩ := exists_isBase V W
  have h0 := hβ.pos
  obtain ⟨B, hB, h⟩ := G.exists_cut hC le_rfl (show 0 < β / 3 by linarith)
    (show β / 3 < 2 * β / 3 by linarith) (by linarith) hβ
  obtain ⟨a, ha, haB⟩ := ((Ioo_infinite (show 0 < β / 3 by linarith)).sdiff hB).nonempty
  obtain ⟨b, hb, hbB⟩ := ((Ioo_infinite (show 2 * β / 3 < β by linarith)).sdiff hB).nonempty
  obtain ⟨K⟩ := h a b haB hbB ha hb
  exact ⟨_, a, b, K, hβ.of_lt ha.1 (by linarith [ha.2]), by linarith [ha.2, hb.1],
    by linarith [ha.1, hb.2, hβ.lt_one], rfl⟩

end Class

variable (k : Type w) [Field k] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- **The class of a net is linear** in the value in a disc off a column before all boundary
points. -/
theorem sum_class_eq_zero (hC : IsUnitCentral C) {α β : ℝ} (h0 : 0 ≤ α) (hαβ : α < β)
    (hβ : IsBase V W β) {g : ℂ → Cylinder} (hg : IsEmbeddedDisc orientation univ g)
    (hO : ∀ w ∈ unitSquare, ∃ x ∈ Ioo β (α + 1), ∃ y ∈ Ioo (0 : ℝ) 1, g w = proj ⟨x, y⟩) {n : ℕ}
    (q : Fin n → k) (G : Fin n → Net V W) {L : List (Leg C)} {y : Fin n → (𝟙_ C ⟶ legsObj L)}
    (hag : ∀ i j, (G i).AgreeOutside (G j).toGraphData (g '' unitSquare))
    (hy : ∀ i, HasValue (G i).toGraphData g unitSquare L (y i)) (hsum : ∑ i, q i • y i = 0)
    {x : Fin n → TensorCat.Tube.Hom k (lineObj (downLine V.points)) (lineObj (downLine W.points))}
    (hx : ∀ i, HasClass k (G i).toGraphData V W (x i)) : ∑ i, q i • x i = 0 := by
  rcases isEmpty_or_nonempty (Fin n) with he | ⟨⟨i₀⟩⟩
  · exact Fintype.sum_empty _
  have hd : 0 < β - α := by linarith
  obtain ⟨B, hB, h⟩ := (G i₀).exists_cut hC h0 (show α < α + (β - α) / 3 by linarith)
    (show α + (β - α) / 3 < β - (β - α) / 3 by linarith) (by linarith) hβ
  obtain ⟨a, ⟨haα, ha⟩, haB⟩ :=
    ((Ioo_infinite (show α < α + (β - α) / 3 by linarith)).sdiff hB).nonempty
  obtain ⟨b, ⟨hb, hbβ⟩, hbB⟩ :=
    ((Ioo_infinite (show β - (β - α) / 3 < β by linarith)).sdiff hB).nonempty
  obtain ⟨K⟩ := h a b haB hbB ⟨haα, ha⟩ ⟨hb, hbβ⟩
  have hβ1 := hβ.lt_one
  have hab : a < b := by linarith
  have hba : IsBase V W a := hβ.of_lt (by linarith) (by linarith)
  have hK : IsClosed (g '' unitSquare) :=
    (isCompact_unitSquare.image_of_continuousOn (continuousOn_disc hg)).isClosed
  have hdis : Disjoint (patch a b 0 1 '' unitSquare) (g '' unitSquare) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
    obtain ⟨u, hu, v, hv, e⟩ := hO w hw
    have hzr := (rectMap_mem hab.le zero_le_one hz).1
    obtain ⟨⟨m, hm⟩, -⟩ := proj_eq_iff.1 (hwz.symm.trans e)
    simp only at hm
    have h1 : (-1 : ℝ) < m := by linarith [hzr.1, hu.2]
    have h2 : (m : ℝ) < 0 := by linarith [hzr.2, hu.1]
    norm_cast at h1 h2
    omega
  obtain ⟨f, hf⟩ := exists_linear_squareValue (k := k) hC
    (isEmbeddedDisc_patch (U := univ) (show b < a + 1 by linarith) (by linarith) one_pos
      fun _ _ _ _ => trivial) hg (by
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨u, hu, v, hv, e⟩ := hO w hw
      exact e ▸ proj_mem_patch ⟨hbβ.trans hu.1, by linarith [hu.2]⟩ hv)
    (fun i => (G i).toColouredGraph) hy hag K.isValue₂
  obtain ⟨F, hF⟩ := exists_linear_cutClass k K.eq_M K.lines K.c₁
  have hxi : ∀ i, x i = F (f (y i)) := fun i => (hx i).eq hC (G i)
    ⟨a, b, { K with
      c₂ := f (y i)
      isValue₁ := K.isValue₁.of_agreeOutside (G i).toColouredGraph hK (hag i₀ i) hdis
      isValue₂ := hf i }, hba, hab, by linarith, (hF _).symm⟩
  simp only [hxi, ← map_smul, ← map_sum, hsum, map_zero]

variable (V W) in
/-- The classes of the nets extend to a function of graphs that kills the null combinations of the
discs in the open annulus. -/
theorem exists_killsNullGraphs (hC : IsUnitCentral C) :
    ∃ f : ColouredGraph C orientation (∅ : Set Cylinder)ᶜ →
        TensorCat.Tube.Hom k (lineObj (downLine V.points)) (lineObj (downLine W.points)),
      (∀ (G : ColouredGraph C orientation (∅ : Set Cylinder)ᶜ) (N : Net V W),
        N.toGraphData = G.toGraphData → HasClass k N.toGraphData V W (f G)) ∧
      ∀ h, IsEmbeddedDisc orientation {x | height x ∈ Ioo 0 1} h → KillsNullGraphs k f h := by
  classical
  let f : ColouredGraph C orientation (∅ : Set Cylinder)ᶜ →
      TensorCat.Tube.Hom k (lineObj (downLine V.points)) (lineObj (downLine W.points)) := fun G =>
    if h : ∃ x, (∃ N : Net V W, N.toGraphData = G.toGraphData) ∧ HasClass k G.toGraphData V W x
    then h.choose else 0
  have hf : ∀ (G : ColouredGraph C orientation (∅ : Set Cylinder)ᶜ) (N : Net V W),
      N.toGraphData = G.toGraphData → HasClass k N.toGraphData V W (f G) := fun G N e => by
    obtain ⟨x, hx⟩ := N.exists_hasClass k hC
    rw [e] at hx ⊢
    have h : ∃ x, (∃ N : Net V W, N.toGraphData = G.toGraphData) ∧
        HasClass k G.toGraphData V W x := ⟨x, ⟨N, e⟩, hx⟩
    simpa only [f, dif_pos h] using h.choose_spec.2
  refine ⟨f, hf, fun h hd => IsLocallyNull.killsNullGraphs hC (hd.mono (subset_univ _)) finite_empty
    (fun _ _ h => absurd h (notMem_empty _)) ⟨fun z hz _ => ?_,
      fun _ _ h => absurd h (notMem_empty _)⟩⟩
  obtain ⟨γ, hγ⟩ := exists_isBase V W
  have hγ0 := hγ.pos
  obtain ⟨p, hp⟩ := surjective_proj (h z)
  have hy : p.im ∈ Ioo (0 : ℝ) 1 := by
    have := hd.mapsTo hz
    rw [← hp] at this
    exact this
  obtain ⟨x, hx0, hx1, hx⟩ : ∃ x : ℝ, γ / 2 ≤ x ∧ x < γ / 2 + 1 ∧ proj ⟨x, p.im⟩ = h z := by
    refine ⟨p.re - ⌊p.re - γ / 2⌋, by linarith [Int.floor_le (p.re - γ / 2)],
      by linarith [Int.lt_floor_add_one (p.re - γ / 2)], ?_⟩
    rw [← hp]
    exact proj_eq_iff.2 ⟨⟨-⌊p.re - γ / 2⌋, by push_cast; ring⟩, rfl⟩
  obtain ⟨α, hα, hα'⟩ := exists_between
    (show max (x - 1) 0 < min x γ from max_lt (lt_min (by linarith) (by linarith))
      (lt_min (by linarith) hγ0))
  obtain ⟨β, hβ, hβ'⟩ := exists_between hα'
  obtain ⟨hα1, hα0⟩ := max_lt_iff.1 hα
  obtain ⟨hβx, hβγ⟩ := lt_min_iff.1 hβ'
  refine ⟨proj, Ioo β (α + 1) ×ℂ Ioo 0 1, isPlaneChart_proj (isOpen_Ioo.reProdIm isOpen_Ioo)
    (((convex_Ioo _ _).linear_preimage Complex.reLm).inter
      ((convex_Ioo _ _).linear_preimage Complex.imLm)) (fun u hu v hv => by
        linarith [hu.1.2, hv.1.1]), ⟨⟨x, p.im⟩, ⟨⟨hβx, by simp only; linarith⟩, hy⟩, hx⟩,
    disjoint_empty _, fun A hA hAO => ?_⟩
  intro n q G L y hag hval hsum
  have hg : IsEmbeddedDisc orientation {x | height x ∈ Ioo 0 1} (proj ∘ A) :=
    isEmbeddedDisc_proj hA (fun u hu v hv => by
      linarith [(hAO (mem_image_of_mem A hu)).1.2, (hAO (mem_image_of_mem A hv)).1.1])
      fun u hu => (hAO (mem_image_of_mem A hu)).2
  by_cases hN : ∃ i, ∃ N : Net V W, N.toGraphData = (G i).toGraphData
  · obtain ⟨i₀, N₀, hN₀⟩ := hN
    have key : ∀ i, ∃ N : Net V W, N.toGraphData = (G i).toGraphData := fun i => by
      obtain ⟨N, hN⟩ := N₀.exists_of_agreeOutside ((G i).ofSubset (subset_univ _))
        (isCompact_unitSquare.image_of_continuousOn (continuousOn_disc hg))
        (by rintro _ ⟨u, hu, rfl⟩; exact hg.mapsTo hu) (hN₀ ▸ hag i i₀)
      exact ⟨N, congrArg ColouredGraph.toGraphData hN⟩
    choose N hN using key
    exact sum_class_eq_zero k hC hα0.le hβ (hγ.of_lt (by linarith) hβγ)
      (hg.mono (subset_univ _)) (fun u hu => ⟨_, (hAO (mem_image_of_mem A hu)).1, _,
        (hAO (mem_image_of_mem A hu)).2, rfl⟩) q N (fun i j => by rw [hN i, hN j]; exact hag i j)
      (fun i => by rw [hN i]; exact hval i) hsum fun i => hf _ _ (hN i)
  · have h0 : ∀ i, f (G i) = 0 := fun i => dif_neg fun ⟨_, h, _⟩ => hN ⟨i, h⟩
    simp [h0]

/-- **The morphism of a net**: the linear map that carries every net on the annulus to its class in
the tube category. -/
noncomputable def toTube (hC : IsUnitCentral C) : NetHom k V W →ₗ[k]
    TensorCat.Tube.Hom k (lineObj (downLine V.points)) (lineObj (downLine W.points)) :=
  Submodule.liftQ _ (Finsupp.linearCombination k fun G : Net V W => (G.exists_hasClass k hC).choose)
    (Submodule.span_le.2 (by
      rintro _ ⟨n, q, G, L, h, y, hd, hy, hag, hsum, rfl⟩
      obtain ⟨f, hf, hkill⟩ := exists_killsNullGraphs V W k hC
      have e : ∀ i, ((G i).exists_hasClass k hC).choose =
          f ((G i).ofSubset (by simp)) := fun i =>
        ((G i).exists_hasClass k hC).choose_spec.eq hC (G i) (hf _ _ rfl)
      have := hkill h hd q (fun i => (G i).ofSubset (by simp)) L y (fun i j => hag i j) hy hsum
      simpa [e] using this))

variable {k} in
/-- The class for any radii. -/
theorem toTube_mk (hC : IsUnitCentral C) (G : Net V W)
    {x : TensorCat.Tube.Hom k (lineObj (downLine V.points)) (lineObj (downLine W.points))}
    (hx : HasClass k G.toGraphData V W x) : toTube k hC (NetHom.mk k G) = x := by
  refine (Submodule.liftQ_apply _ _ _).trans ?_
  rw [Finsupp.linearCombination_single, one_smul]
  exact (G.exists_hasClass k hC).choose_spec.eq hC G hx

/-- **The class from two columns**: any two radii will do, the first one before all boundary
points. -/
theorem toTube_mk_of_values (hC : IsUnitCentral C) (G : Net V W) (ha : IsBase V W a) (hab : a < b)
    (hb : b < a + 1) {b₁ M t₁ l b₂ r t₂ M' : List (C × Bool)}
    {c₁ : 𝟙_ C ⟶ lineObj (b₁ ++ (M ++ (t₁ ++ l)))} {c₂ : 𝟙_ C ⟶ lineObj (b₂ ++ (r ++ (t₂ ++ M')))}
    (H₁ : IsSquareValue G.toGraphData (patch a b 0 1) b₁ M t₁ l c₁)
    (H₂ : IsSquareValue G.toGraphData (patch b (a + 1) 0 1) b₂ r t₂ M' c₂) :
    ∃ (eM : M' = oppositeLine M) (h : (b₁ ++ b₂) ++ (r ++ ((t₂ ++ t₁) ++ l)) =
        (downLine W.points ++ r) ++ oppositeLine (r ++ downLine V.points)),
      toTube k hC (NetHom.mk k G) =
        cutClass k r (downLine V.points) (downLine W.points) h (hGlue eM c₁ c₂) := by
  obtain ⟨e₁, e₂, e₃, e₄⟩ := G.two_columns hC ha hab hb H₁ H₂
  let K : Cut G.toGraphData (downLine V.points) (downLine W.points) a b :=
    ⟨_, _, _, _, _, _, _, _, _, _, H₁, H₂, e₁, e₂, e₃, e₄⟩
  exact ⟨e₁, K.lines, toTube_mk hC G ⟨a, b, K, ha, hab, hb, rfl⟩⟩

end FurtherTheorems.AnnularNets
