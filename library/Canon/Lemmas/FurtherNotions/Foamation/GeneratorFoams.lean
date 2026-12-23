/-
The foams of the generating diagrams of categorified quantum sl_m satisfy its relations.
-/
import Canon.Lemmas.FoamCategories.Foamation.GeneratorFoams
import Canon.Lemmas.FurtherNotions.Foamation.TableTranslation

/-!
# The foams of generating diagrams satisfy the relations

Between two ladders of words a 2-morphism of foams may be the foam of a combination of diagrams.
This is so for the foams of generating diagrams and is kept by composition, so relations between
diagrams give equations between the foams of generating diagrams.

* `FurtherNotions.Foamation.IsLadder`: the ladder of a word.
* `FurtherNotions.Foamation.IsFoamOf`: the foam of a combination of diagrams.
* `FurtherNotions.Foamation.isFoamOf_generatorFoam`: the foam of a generating diagram.
* `FurtherNotions.Foamation.IsFoamOf.comp`, `FurtherNotions.Foamation.IsFoamOf.whiskerLeft`,
  `FurtherNotions.Foamation.IsFoamOf.whiskerRight`: composites, and ladders on the two sides.
* `FurtherNotions.Foamation.IsFoamOf.eq`: diagrams that are equal by relations have the same foams.
-/

open CategoryTheory Bicategory PresentedBicategory FoamCat FoamCat.Sl2 FurtherTheory
  FurtherTheory.NodeReversal

noncomputable section

namespace FurtherNotions.Foamation

variable {m N : ℕ} {lam mu nu xi : Fin (m - 1) → ℤ}

/-- The labels of the weight `λ`, numbered from the front, as an object of foams. -/
abbrev frontObj (N : ℕ) (lam : Fin (m - 1) → ℤ) : Foam m := Foam.obj m (region true N lam)

/-- The 1-morphism `F` is the ladder of the word `w` with the shift `t`. -/
class IsLadder (F : frontObj N lam ⟶ frontObj N mu)
    (w : outParam (List (KacMoody.Letter (Fin (m - 1))))) (t : outParam ℤ) : Prop where
  /-- The word leads from the first weight to the second. -/
  act : wordAct (KacMoody.act (slRoot m)) w lam = mu
  /-- There is at most one summand. -/
  subsingleton : Subsingleton F.ι
  /-- The summand is the ladder of the word. -/
  spec : ∀ p, (F.X p).1.1 = ladderOf true w ∧ (F.X p).2 = t
  /-- There is a summand if the ladder does not meet the zero object. -/
  nonempty : wordAct Rung.act (ladderOf true w) (region true N lam) ≠ none → Nonempty F.ι

/-- The ladder of a word. -/
theorem isLadder_ladderSum {w : List (KacMoody.Letter (Fin (m - 1)))}
    (h : wordAct (KacMoody.act (slRoot m)) w lam = mu) (t : ℤ) :
    IsLadder (Foam.ladderSum (frontObj N lam) (frontObj N mu) (ladderOf true w) t) w t where
  act := h
  subsingleton := subsingleton_ladderSum _ t
  spec p := ⟨((ladderSum_spec _ t).2.1 p).1, ((ladderSum_spec _ t).2.1 p).2.1⟩
  nonempty hw := by
    have e := wordAct_region true N hw
    rw [h] at e
    rw [e] at hw
    exact (ladderSum_spec _ t).2.2 ⟨e, hw⟩

instance : IsLadder (𝟙 (frontObj N lam)) [] 0 where
  act := rfl
  subsingleton := inferInstanceAs (Subsingleton PUnit)
  spec _ := ⟨rfl, rfl⟩
  nonempty _ := ⟨PUnit.unit⟩

instance (F : frontObj N lam ⟶ frontObj N mu) (G : frontObj N mu ⟶ frontObj N nu)
    {w v : List (KacMoody.Letter (Fin (m - 1)))} {s t : ℤ} [hF : IsLadder F w s]
    [hG : IsLadder G v t] : IsLadder (F ≫ G) (v ++ w) (s + t) where
  act := wordAct_append_of_eq hF.act hG.act
  subsingleton :=
    have := hF.subsingleton
    have := hG.subsingleton
    inferInstanceAs (Subsingleton (F.ι × G.ι))
  spec p := ⟨(congrArg₂ (· ++ ·) (hG.spec p.2).1 (hF.spec p.1).1).trans (List.map_append ..).symm,
    congrArg₂ (· + ·) (hF.spec p.1).2 (hG.spec p.2).2⟩
  nonempty h := by
    obtain ⟨h₁, h₂⟩ := (wordAct_append_ne_none true N lam v w).1 h
    rw [hF.act] at h₂
    exact nonempty_prod.2 ⟨hF.nonempty h₁, hG.nonempty h₂⟩

variable {F G H : frontObj N lam ⟶ frontObj N mu} {u v w : List (KacMoody.Letter (Fin (m - 1)))}
  {r s t : ℤ} {γ δ : SlCell m}

/-- The 2-morphism `η` between ladders of words is the foam of the combination `γ` of diagrams
between these words. -/
structure IsFoamOf (η : F ⟶ G) (γ : SlCell m) [IsLadder F u s] [IsLadder G v t] : Prop where
  /-- The combination is one of diagrams between the two words. -/
  mem : γ ∈ uCells lam u v
  /-- Its foam has the class `η`. -/
  rep : Rep η fun _ _ => diagramFoam true (region true N lam) γ

section Vertical

variable [hF : IsLadder F u s] [hG : IsLadder G v t] [hH : IsLadder H w r]

/-- **Diagrams that are equal by relations have the same foams.** -/
theorem IsFoamOf.eq {η θ : F ⟶ G} (hη : IsFoamOf η γ) (hθ : IsFoamOf θ δ)
    (h : γ - δ ∈ uRel lam u v) : η = θ :=
  (hη.rep.of_sub_mem (fun p q => by
    rw [(hF.spec p).1, (hG.spec q).1, ← map_sub]
    exact diagramFoam_mem_foamIdeal (.inr rfl) h) fun p q => hθ.rep.mem_cells p q).ext hθ.rep
      fun _ _ => rfl

/-- The identity is the foam of the empty diagram. -/
theorem isFoamOf_id (F : frontObj N lam ⟶ frontObj N mu) [hF : IsLadder F u s] :
    IsFoamOf (𝟙 F) 1 where
  mem := one_mem_cells _ _
  rep := by
    have := hF.subsingleton
    simpa only [map_one] using rep_const_of_subsingleton (rep_id F)

/-- The zero combination has the foam zero. -/
theorem isFoamOf_zero : IsFoamOf (0 : F ⟶ G) 0 where
  mem := zero_mem _
  rep p q := by
    have e := map_zero (diagramFoam true (region true N lam))
    exact ⟨e ▸ zero_mem _, (cell_zero _ _).symm.trans (cell_congr e.symm)⟩

/-- The foam of a sum. -/
theorem IsFoamOf.add {η θ : F ⟶ G} (hη : IsFoamOf η γ) (hθ : IsFoamOf θ δ) :
    IsFoamOf (η + θ) (γ + δ) where
  mem := add_mem hη.mem hθ.mem
  rep := by
    simpa only [map_add] using hη.rep.add hθ.rep

/-- The foam of a multiple. -/
theorem IsFoamOf.zsmul {η : F ⟶ G} (hη : IsFoamOf η γ) (n : ℤ) : IsFoamOf (n • η) (n • γ) where
  mem := Submodule.smul_mem _ n hη.mem
  rep p q := by
    obtain ⟨h, e⟩ := hη.rep p q
    rw [map_smul]
    exact ⟨Submodule.smul_mem _ n h, (congrArg (n • ·) e).trans (cell_smul n h).symm⟩

/-- The foam of a difference. -/
theorem IsFoamOf.sub {η θ : F ⟶ G} (hη : IsFoamOf η γ) (hθ : IsFoamOf θ δ) :
    IsFoamOf (η - θ) (γ - δ) := by
  have h := hη.add (hθ.zsmul (-1))
  rwa [neg_one_zsmul, neg_one_zsmul, ← sub_eq_add_neg, ← sub_eq_add_neg] at h

/-- **The foam of a vertical composite.** -/
theorem IsFoamOf.comp {η : F ⟶ G} {θ : G ⟶ H} (hη : IsFoamOf η γ) (hθ : IsFoamOf θ δ) :
    IsFoamOf (η ≫ θ) (γ * δ) where
  mem := mul_mem_cells hη.mem hθ.mem
  rep := by
    rw [map_mul]
    by_cases h : Nonempty G.ι
    · exact rep_comp_const hη.rep hθ.rep hG.subsingleton fun _ _ => h
    · have := not_nonempty_iff.1 h
      have hc {γ : SlCell m} {u v : List (KacMoody.Letter (Fin (m - 1)))}
          (hγ : γ ∈ uCells lam u v) := diagramFoam_mem_cells (front := true)
            (y := region true N lam) hγ
      refine (hη.rep.comp hθ.rep).of_sub_mem (fun p q => ?_) fun p q => ?_
      · rw [(hF.spec p).1, (hH.spec q).1, Fintype.sum_empty, zero_sub]
        have h₁ := mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells' (hc hη.mem)
          (one_mem_foamIdeal (mt hG.nonempty h))) (hc hθ.mem)
        rw [mul_one] at h₁
        exact neg_mem h₁
      · rw [(hF.spec p).1, (hH.spec q).1]
        exact mul_mem_cells (hc hη.mem) (hc hθ.mem)

/-- The unit foam between ladders of one word with one shift. -/
theorem isFoamOf_matrix_one (F G : frontObj N lam ⟶ frontObj N mu) [hF : IsLadder F u s]
    [hG : IsLadder G v t] (hw : u = v) (hs : s = t) : IsFoamOf (Foam.matrix 1 F G) 1 where
  mem := one_mem_cells_of_eq _ hw
  rep := by
    simpa only [map_one] using rep_matrix_one fun p q =>
      ⟨(hF.spec p).1.trans ((congrArg _ hw).trans (hG.spec q).1.symm),
        (hF.spec p).2.trans (hs.trans (hG.spec q).2.symm)⟩

/-- The inverse of the foam of the empty diagram. -/
theorem IsFoamOf.inv {e : F ≅ G} (h : IsFoamOf e.hom 1) (hw : u = v) (hs : s = t) :
    IsFoamOf e.inv 1 := by
  have k := isFoamOf_matrix_one G F hw.symm hs.symm
  rwa [(Iso.hom_comp_eq_id e).1 ((h.comp k).eq (isFoamOf_id F) (by simp))] at k

end Vertical

section Horizontal

/-- A summand of the ladder of a word leads to the labels of the second weight. -/
theorem wordAct_of_summand {F : frontObj N lam ⟶ frontObj N mu} [hF : IsLadder F w t] (p : F.ι) :
    wordAct Rung.act (ladderOf true w) (region true N lam) = region true N mu :=
  (congrArg (fun l => wordAct Rung.act l (region true N lam)) (hF.spec p).1).symm.trans
    (F.X p).1.2

/-- **A ladder below a foam.** -/
theorem IsFoamOf.whiskerLeft (F : frontObj N lam ⟶ frontObj N mu) [hF : IsLadder F w r]
    {G H : frontObj N mu ⟶ frontObj N nu} [hG : IsLadder G u s] [hH : IsLadder H v t] {η : G ⟶ H}
    (h : IsFoamOf η γ) : IsFoamOf (F ◁ η) (whisk ℤ [] w γ) where
  mem := Hom₂.whisk_mem_cells_of_eq [] w hF.act rfl rfl h.mem
  rep p q := by
    have := hF.subsingleton
    obtain ⟨h₁, e⟩ := (rep_const_of_subsingleton (rep_id F)).matCompMap h.rep p q
    have e' : whisk ℤ (G.X p.2).1.1 [] (1 : Cell m) *
        whisk ℤ [] (F.X q.1).1.1 (diagramFoam true (region true N mu) γ) =
          diagramFoam true (region true N lam) (whisk ℤ [] w γ) := by
      rw [map_one, one_mul, (hF.spec q.1).1, diagramFoam_whisk, wordAct_of_summand p.1]
      rfl
    exact ⟨e' ▸ h₁, e.trans (cell_congr e')⟩

/-- **A ladder above a foam.** -/
theorem IsFoamOf.whiskerRight {F G : frontObj N lam ⟶ frontObj N mu} [hF : IsLadder F u s]
    [hG : IsLadder G v t] {η : F ⟶ G} (h : IsFoamOf η γ) (H : frontObj N mu ⟶ frontObj N nu)
    [hH : IsLadder H w r] : IsFoamOf (η ▷ H) (whisk ℤ w [] γ) where
  mem := Hom₂.whisk_mem_cells_of_eq w [] rfl (List.append_nil _) (List.append_nil _) h.mem
  rep p q := by
    have := hH.subsingleton
    obtain ⟨h₁, e⟩ := h.rep.matCompMap (rep_const_of_subsingleton (rep_id H)) p q
    have e' : whisk ℤ (H.X p.2).1.1 [] (diagramFoam true (region true N lam) γ) *
        whisk ℤ [] (G.X q.1).1.1 (1 : Cell m) =
          diagramFoam true (region true N lam) (whisk ℤ w [] γ) := by
      rw [map_one, mul_one, (hH.spec p.2).1, diagramFoam_whisk]
      rfl
    exact ⟨e' ▸ h₁, e.trans (cell_congr e')⟩

/-- An associator is the foam of the empty diagram. -/
theorem isFoamOf_associator (F : frontObj N lam ⟶ frontObj N mu) (G : frontObj N mu ⟶ frontObj N nu)
    (H : frontObj N nu ⟶ frontObj N xi) [hF : IsLadder F u r] [hG : IsLadder G v s]
    [hH : IsLadder H w t] : IsFoamOf (α_ F G H).hom 1 where
  mem := one_mem_cells_of_eq _ (List.append_assoc _ _ _).symm
  rep := by
    have := hF.subsingleton
    have := hG.subsingleton
    have := hH.subsingleton
    have : Subsingleton (F ≫ G ≫ H).ι := inferInstanceAs (Subsingleton (F.ι × G.ι × H.ι))
    simpa only [map_one] using rep_const_of_subsingleton (rep_associator F G H)

/-- A left unitor is the foam of the empty diagram. -/
theorem isFoamOf_leftUnitor (F : frontObj N lam ⟶ frontObj N mu) [hF : IsLadder F u r] :
    IsFoamOf (λ_ F).hom 1 where
  mem := one_mem_cells_of_eq _ (List.append_nil _)
  rep := by
    have := hF.subsingleton
    simpa only [map_one] using rep_const_of_subsingleton (rep_leftUnitor F)

/-- A right unitor is the foam of the empty diagram. -/
theorem isFoamOf_rightUnitor (F : frontObj N lam ⟶ frontObj N mu) [hF : IsLadder F u r] :
    IsFoamOf (ρ_ F).hom 1 where
  mem := one_mem_cells_of_eq _ (List.nil_append _)
  rep := by
    have := hF.subsingleton
    simpa only [map_one] using rep_const_of_subsingleton (rep_rightUnitor F)

end Horizontal

section Matrices

/-- The diagram of the source goes to the foam that is drawn for it. -/
theorem diagramFoam_smul_gen (front : Bool) (g : SlGen m) (y : Option (Labels m)) :
    diagramFoam front y ((sourceSign front g : ℤ) • FreeAlgebra.ι ℤ ([], g, [])) =
      drawnFoam front g y := by
  rw [map_smul, diagramFoam_gen, sourceFoam, smul_smul, Int.units_coe_mul_self, one_smul]

variable {F G : frontObj N lam ⟶ frontObj N mu} [hF : IsLadder F u s] [hG : IsLadder G v t]

/-- **The matrix of the foam of a combination of diagrams** between two ladders, if the shifts
differ by its degree. -/
theorem isFoamOf_matrix (hγ : γ ∈ uCells lam u v)
    (hd : γ ∈ PreCell.homogeneousPart ℤ uDegree (s - t)) :
    IsFoamOf (Foam.matrix (diagramFoam true (region true N lam) γ) F G) γ := by
  refine ⟨hγ, rep_matrix fun p q => ?_⟩
  have key : ∀ f g : (PresentedBicategory.mk (region true N lam) : FoamDiagrams m) ⟶
      .mk (region true N mu), f.1 = ladderOf true u → g.1 = ladderOf true v →
      ∃ hc, cell f g (diagramFoam true (region true N lam) γ) hc ∈ Grading.deg f g (s - t) := by
    rintro ⟨_, hf⟩ ⟨_, hg⟩ rfl rfl
    exact ⟨diagramFoam_mem_cells hγ, diagramFoam_mem_deg (front := true) (N := N)
      (f := (homMk u hF.act : (PresentedBicategory.mk lam : UDiagrams m) ⟶ .mk mu))
      (g := homMk v hG.act) hγ (Hom₂.mk_mem_degree _ hd) (.inr rfl) hf hg⟩
  rw [(hF.spec p).2, (hG.spec q).2]
  exact key _ _ (hF.spec p).1 (hG.spec q).1

/-- **The foam of a generating diagram** between the ladders of its words, if the shifts differ by
its degree. -/
theorem isFoamOf_generatorFoam (g : SlGen m) (hx : g.reg KacMoody.leftReg = lam)
    (hu : g.dom KacMoody.leftDom = u) (hv : g.cod KacMoody.leftCod = v)
    (hd : s - t = g.deg (QuantumGroup.glCartan m) (slCoroot m)
      (KacMoody.leftDeg (QuantumGroup.glCartan m) (slCoroot m))) :
    IsFoamOf (generatorFoam true N g F G)
      ((sourceSign true g : ℤ) • FreeAlgebra.ι ℤ ([], g, [])) := by
  subst hx hu hv
  have hn : (sourceSign true g : ℤ) • (FreeAlgebra.ι ℤ ([], g, []) : SlCell m) ∈
      PreCell.homogeneousPart ℤ uDegree (s - t) := by
    have h := ι_mem_homogeneousPart (k := ℤ) (gdeg := uDegree)
      (([], g, []) : Layer (KacMoody.Letter (Fin (m - 1))) (SlGen m))
    rw [hd]
    exact Submodule.smul_mem _ _ h
  have k := isFoamOf_matrix (F := F) (G := G)
    (Submodule.smul_mem _ (sourceSign true g : ℤ) (ι_mem_uCells g)) hn
  rwa [diagramFoam_smul_gen] at k

/-- A generating diagram that is the same in the source. -/
theorem isFoamOf_generatorFoam_of_eq_one (g : SlGen m) (hs : sourceSign true g = 1)
    (hx : g.reg KacMoody.leftReg = lam) (hu : g.dom KacMoody.leftDom = u)
    (hv : g.cod KacMoody.leftCod = v) {d : ℤ} (hg : g.deg (QuantumGroup.glCartan m) (slCoroot m)
      (KacMoody.leftDeg (QuantumGroup.glCartan m) (slCoroot m)) = d) (hd : s - t = d) :
    IsFoamOf (generatorFoam true N g F G) (FreeAlgebra.ι ℤ ([], g, [])) := by
  have k := isFoamOf_generatorFoam g (F := F) (G := G) hx hu hv (hd.trans hg.symm)
  rwa [hs, Units.val_one, one_smul] at k

end Matrices

section Strands

open KacMoody

variable {i j : Fin (m - 1)} {F G : frontObj N lam ⟶ frontObj N mu}

/-- A letter below a diagram. -/
theorem whisk_gen_left (F : frontObj N lam ⟶ frontObj N mu) [hF : IsLadder F w r]
    (u v : List (Letter (Fin (m - 1)))) (g : (Fin (m - 1) → ℤ) → SlGen m) :
    whisk ℤ [] w (gen ℤ (slRoot m) mu u g v) = gen ℤ (slRoot m) lam u g (v ++ w) := by
  rw [gen, gen, whisk_ι, wordAct_append, hF.act]
  rfl

/-- Letters above a diagram. -/
theorem whisk_gen_right (w u : List (Letter (Fin (m - 1)))) (g : (Fin (m - 1) → ℤ) → SlGen m)
    (v : List (Letter (Fin (m - 1)))) :
    whisk ℤ w [] (gen ℤ (slRoot m) lam u g v) = gen ℤ (slRoot m) lam (w ++ u) g v := by
  rw [gen, gen, whisk_ι, List.append_nil]

/-- A dot beside letters goes to the dot on its rung. -/
theorem diagramFoam_dot (y : Option (Labels m)) (lam : Fin (m - 1) → ℤ)
    (u : List (Letter (Fin (m - 1)))) (i : Fin (m - 1)) (v : List (Letter (Fin (m - 1)))) :
    diagramFoam true y (gen ℤ (slRoot m) lam u (Gen.dot i) v) =
      foamCell y (ladderOf true u) (.rungDot (1, i.rev)) (ladderOf true v) := by
  refine (FreeAlgebra.lift_ι_apply _ _).trans ((one_smul ℤ _).trans ?_)
  refine (whisk_foamCell _ _ _ _ _).trans ?_
  rw [List.append_nil, List.nil_append]
  rfl

/-- The foam of a dot. -/
theorem isFoamOf_dot [IsLadder F [(1, i)] s] [IsLadder G [(1, i)] t] (h : s - t = 2) :
    IsFoamOf (generatorFoam true N (Gen.dot i lam) F G) (gen ℤ (slRoot m) lam [] (Gen.dot i) []) :=
  isFoamOf_generatorFoam_of_eq_one _ rfl rfl rfl rfl rfl h

/-- The foam of a crossing. -/
theorem isFoamOf_cross [IsLadder F [(1, i), (1, j)] s] [IsLadder G [(1, j), (1, i)] t]
    (h : s - t = -(QuantumGroup.glCartan m).cartan i j) :
    IsFoamOf (generatorFoam true N (Gen.cross i j lam) F G)
      (gen ℤ (slRoot m) lam [] (Gen.cross i j) []) :=
  isFoamOf_generatorFoam_of_eq_one _ (ite_self _) rfl rfl rfl
    (by simp [Gen.cross, Gen.deg, glCartan_d]) h

variable {F : frontObj N lam ⟶ frontObj N lam}

/-- The foam of the cup into `F_i E_i`. -/
theorem isFoamOf_unit [IsLadder F [(-1, i), (1, i)] s] (h : s = -(lam i + 1)) :
    IsFoamOf (generatorFoam true N (Gen.unit i lam) (𝟙 _) F)
      (gen ℤ (slRoot m) lam [] (Gen.unit i) []) :=
  isFoamOf_generatorFoam_of_eq_one _ rfl rfl rfl rfl rfl
    (by simp [h, Gen.unit, Gen.deg, glCartan_d, slCoroot, add_comm])

/-- The foam of the cap on `E_i F_i`. -/
theorem isFoamOf_counit [IsLadder F [(1, i), (-1, i)] s] (h : s = 1 - lam i) :
    IsFoamOf (generatorFoam true N (Gen.counit i lam) F (𝟙 _))
      (gen ℤ (slRoot m) lam [] (Gen.counit i) []) :=
  isFoamOf_generatorFoam_of_eq_one _ rfl rfl rfl rfl rfl
    (by simp [h, Gen.counit, Gen.deg, glCartan_d, slCoroot])

/-- The foam of the cup into `E_i F_i`. -/
theorem isFoamOf_lunit [IsLadder F [(1, i), (-1, i)] s] (h : s = lam i - 1) :
    IsFoamOf (generatorFoam true N (Gen.lunit i lam) (𝟙 _) F)
      ((slBubble ℤ m lam i : ℤ) • gen ℤ (slRoot m) lam [] (Gen.lunit i) []) := by
  have k := isFoamOf_generatorFoam (Gen.lunit i lam) (F := 𝟙 _) (G := F) rfl rfl rfl
    (by simp [h, Gen.lunit, Gen.extra, Gen.deg, leftDeg, glCartan_d, slCoroot])
  rwa [show sourceSign true (Gen.lunit i lam) = slBubble ℤ m lam i from
    (congrArg (· * _) (one_zpow _)).trans (one_mul _)] at k

/-- The foam of the cap on `F_i E_i`. -/
theorem isFoamOf_lcounit [IsLadder F [(-1, i), (1, i)] s] (h : s = 1 + lam i) :
    IsFoamOf (generatorFoam true N (Gen.lcounit i lam) F (𝟙 _))
      ((slBubble ℤ m lam i : ℤ) • gen ℤ (slRoot m) lam [] (Gen.lcounit i) []) := by
  have k := isFoamOf_generatorFoam (Gen.lcounit i lam) (F := F) (G := 𝟙 _) rfl rfl rfl
    (by simp [h, Gen.lcounit, Gen.extra, Gen.deg, leftDeg, glCartan_d, slCoroot])
  rwa [show sourceSign true (Gen.lcounit i lam) = slBubble ℤ m lam i from
    (congrArg (· * _) (one_zpow _)).trans (one_mul _)] at k

end Strands

end FurtherNotions.Foamation
