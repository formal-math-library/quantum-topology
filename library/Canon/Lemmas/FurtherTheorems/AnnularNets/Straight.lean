import Canon.Lemmas.FurtherTheorems.AnnularNets.TwoBars

/-!
# Straight nets on the annulus

For every family of boundary points there is a net of vertical strands. Its class in the tube
category is the identity.

## Main results

* `FurtherTheorems.AnnularNets.exists_straight`: straight nets exist.
* `FurtherTheorems.AnnularNets.toTube_of_isStraight`: they are identities.
-/

namespace FurtherTheorems.AnnularNets

open CategoryTheory MonoidalCategory Autonomous Set Topology
open BordismPresentation.StringNet BordismPresentation.StringNets

universe w v u

section Exists

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]

/-- Vertical strands at different angles are a coloured graph. -/
theorem exists_vertical {P : List (ℝ × C)} (hP : P.Pairwise fun x y => x.1 < y.1)
    (h1 : ∀ x ∈ P, ∀ y ∈ P, y.1 - x.1 < 1) :
    ∃ G : ColouredGraph C orientation (univ : Set Cylinder), G.toGraphData =
      segments (P.map fun x => (⟨x.1, 2⟩, ⟨x.1, -1⟩, x.2)) :=
  exists_segments _ (List.forall_mem_map.2 fun x _ e => by
      have := congrArg Complex.im e
      norm_num at this)
    (List.forall_mem_map.2 fun x _ => by simp)
    (List.pairwise_map.2 (hP.imp_of_mem fun {x y} hx hy hxy s _ t _ => proj_ne_of_lt
      (by rw [lineMap_re, lineMap_re]; simpa using hxy)
      (by rw [lineMap_re, lineMap_re]; simp; linarith [h1 x hx y hy])))

/-- Vertical strands are straight between all heights. -/
theorem isStraight_vertical {P : List (ℝ × C)} {G : ColouredGraph C orientation univ}
    (hG : G.toGraphData = segments (P.map fun x => (⟨x.1, 2⟩, ⟨x.1, -1⟩, x.2))) {s t : ℝ}
    (hs : -1 < s) (hst : s < t) (ht : t < 2) : IsStraight G.toGraphData P s t :=
  isStraight_of_agreeOutside G isClosed_empty (hG ▸ agreeOutside_self G ∅) hst (fun _ _ h => h) ht
    hs (fun x hx => List.mem_map_of_mem hx) fun p hp => .inl (by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
      exact ⟨x, hx, rfl⟩)

/-- Vertical strands are legs outside the middle of the annulus. -/
theorem vertical_agreeOutside (P : List (ℝ × C)) :
    (segments (P.map fun x => ((⟨x.1, 2⟩ : ℂ), (⟨x.1, -1⟩ : ℂ), x.2))).AgreeOutside
      (segments (P.map (fun x => (⟨x.1, 2⟩, ⟨x.1, 3 / 4⟩, x.2)) ++
        P.map fun x => (⟨x.1, 1 / 4⟩, ⟨x.1, -1⟩, x.2)))
      {x | height x ∈ Icc (1 / 4) (1 - 1 / 4)} := by
  have him : ∀ (x u v t : ℝ), height (proj (AffineMap.lineMap (⟨x, u⟩ : ℂ) ⟨x, v⟩ t)) =
      u + t * (v - u) := fun x u v t => lineMap_im _ _ _
  have hline : ∀ {x u v u' v' α β : ℝ}, u' + α * (v' - u') = u → β * (v' - u') = v - u → ∀ t,
      (AffineMap.lineMap (⟨x, u'⟩ : ℂ) ⟨x, v'⟩ (α + β * t) : ℂ) =
        AffineMap.lineMap ⟨x, u⟩ ⟨x, v⟩ t :=
    fun h h' t => by
      apply Complex.ext
      · rw [lineMap_re, lineMap_re]
        ring
      · rw [lineMap_im, lineMap_im]
        linear_combination h + t * h'
  constructor
  · refine segments_occursOutside_of_affine
      (List.forall_mem_map.2 fun x hx a b ha hab hb hn => ?_)
    simp only [mem_ofPred_eq, him] at hn
    by_cases h1 : 3 / 4 < 2 + b * (-1 - 2)
    · exact ⟨_, List.mem_append_left _ (List.mem_map_of_mem hx), rfl, 0, 12 / 5, by norm_num,
        hline (by norm_num) (by norm_num), by linarith, by linarith, fun _ => rfl,
        fun h => by linarith⟩
    by_cases h2 : 2 + a * (-1 - 2) < 1 / 4
    · exact ⟨_, List.mem_append_right _ (List.mem_map_of_mem hx), rfl, -7 / 5, 12 / 5,
        by norm_num, hline (by norm_num) (by norm_num), by linarith, by linarith,
        fun h => by linarith, fun _ => by norm_num⟩
    exfalso
    refine hn (max a (5 / 12)) ⟨le_max_left _ _, max_le hab (by linarith)⟩ ?_
    rcases le_total a (5 / 12) with h | h
    · rw [max_eq_right h]
      norm_num
    · rw [max_eq_left h]
      exact ⟨by linarith, by linarith⟩
  · refine segments_occursOutside_of_affine fun p hp a b ha hab hb hn => ?_
    rcases List.mem_append.1 hp with hp | hp <;> obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp <;>
      simp only [mem_ofPred_eq, him] at hn
    · refine ⟨_, List.mem_map_of_mem hx, rfl, 0, 5 / 12, by norm_num,
        hline (by norm_num) (by norm_num), by linarith, by linarith, fun _ => rfl, fun h => ?_⟩
      subst h
      exact (hn 1 ⟨hab, le_rfl⟩ (by norm_num)).elim
    · refine ⟨_, List.mem_map_of_mem hx, rfl, 7 / 12, 5 / 12, by norm_num,
        hline (by norm_num) (by norm_num), by linarith, by linarith, fun h => ?_,
        fun _ => by norm_num⟩
      subst h
      exact (hn 0 ⟨le_rfl, hab⟩ (by norm_num)).elim

/-- **Straight nets exist.** -/
theorem exists_straight (V : CirclePoints C) :
    ∃ N : Net V V, IsStraight N.toGraphData V.points 0 1 := by
  obtain ⟨G, hG⟩ := exists_vertical V.pairwise fun x hx y hy => by
    linarith [(V.mem x hx).1, (V.mem y hy).2]
  exact ⟨⟨G, 1 / 4, by norm_num, hG ▸ vertical_agreeOutside V.points⟩,
    isStraight_vertical hG (by norm_num) one_pos (by norm_num)⟩

end Exists

section Class

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] {V : CirclePoints C}

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The class of parallel strands. -/
theorem cutClass_cup {T L : List (C × Bool)} (h : L = (T ++ []) ++ oppositeLine ([] ++ T))
    (e : revFlip opposite (oppositeLine T) ++ oppositeLine T = L) :
    cutClass k [] T T h (linePairing.cup (oppositeLine T) ≫ castLine e) =
      TensorCat.Tube.id k (lineObj T) := by
  have e' : ([] : List (C × Bool)) ++ T = T ++ [] := by simp
  have h1 := congrArg (squareHom [] T T [] h) (squareVal_castIso h e' e)
  rw [squareHom_squareVal] at h1
  refine congrArg (TensorCat.Tube.mk k (𝟙_ C)) ((congrArg (splitHom [] T T []) h1.symm).trans ?_)
  rw [splitHom, appIso_nil_inv, appIso_nil_right, castIso_hom_trans_assoc, castIso_refl,
    Iso.refl_hom, Category.id_comp]

/-- **A straight net is an identity.** -/
theorem toTube_of_isStraight (hC : IsUnitCentral C) (N : Net V V)
    (H : IsStraight N.toGraphData V.points 0 1) :
    toTube k hC (NetHom.mk k N) = TensorCat.Tube.id k _ := by
  obtain ⟨β, hβ⟩ := exists_isBase V V
  obtain ⟨b, hb0, hb⟩ := exists_between hβ.pos
  obtain ⟨a, ha0, hab⟩ := exists_between hb0
  have hβ1 := hβ.lt_one
  have ha := hβ.of_lt ha0 (hab.trans hb)
  have hV : ∀ x ∈ V.points, b < x.1 := fun x hx => hb.trans (hβ.top x hx)
  have hP := isPart_after ha0 ha.top hab fun x hx => (hV x hx).ne'
  rw [List.filter_eq_self.2 fun x hx => by simpa using hV x hx] at hP
  have H₁ := H.isParallel N.toColouredGraph one_pos hab (by linarith) (isPart_nil ha0 hV)
  have H₂ := H.isParallel N.toColouredGraph one_pos (show b < a + 1 by linarith) (by linarith) hP
  obtain ⟨eM, h, e⟩ := toTube_mk_of_values k hC N ha hab (by linarith) H₁ H₂
  have e₁ := revFlip_oppositeLine (downLine V.points)
  have e₂ : revFlip opposite (oppositeLine (downLine V.points)) ++
      oppositeLine (downLine V.points) =
        (downLine V.points ++ []) ++ oppositeLine ([] ++ downLine V.points) := by
    rw [← e₁, List.append_nil, List.nil_append]
  rw [e, ← cutClass_cup k e₂ rfl]
  refine cutClass_congr k rfl (h.trans e₂.symm) _ _ ?_
  exact (hGlue_parallel_left eM rfl _).trans ((comp_castLine_heq _ _).trans
    (comp_castLine_heq _ _).symm)

end Class

end FurtherTheorems.AnnularNets
