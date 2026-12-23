/-
Changing one based loop by a conjugation is a chain of moves.
-/
import Canon.Knot.DiscStringLink.Markov
import Canon.Lemmas.LinkHomotopy.Decide.Restrict
import Canon.Lemmas.LinkHomotopy.Markov.ArcChange
import Canon.Lemmas.LinkHomotopy.Markov.BaseChange

/-!
# Moves

The moves of the Markov-type theorem, read in the group of classes of configurations.  Straight
insertion is the detour along the arc, so along two arcs it differs by a conjugation.  Hence a
based system in which one loop is conjugated by another loop off the other strands differs from the
first by a conjugation, a partial conjugation and a conjugation.

## Main definitions and results

* `LinkHomotopy.Moves`: finitely many moves between classes of configurations.
* `LinkHomotopy.insertHom_eq_detourClass`, `LinkHomotopy.Star.exists_rayConj`: the sections.
* `LinkHomotopy.Star.moves_update`: the change of one loop.
-/

open Set Function
open scoped unitInterval
open DiscStringLink (openDisc centres cylinder IsEscapeArc HomotopyClass)

noncomputable section

namespace LinkHomotopy

variable {n : ℕ} {p : Fin (n + 1) ↪ openDisc}

/-- Finitely many moves lead from one class to the other. -/
def Moves (α : Fin (n + 1) → C(I, ℂ)) (a b : ConfigClass p) : Prop :=
  Relation.ReflTransGen (HomotopyClass.IsMove α) ((classEquiv p).symm a) ((classEquiv p).symm b)

variable {α : Fin (n + 1) → C(I, ℂ)}

/-- No move. -/
theorem Moves.refl (a : ConfigClass p) : Moves α a a :=
  Relation.ReflTransGen.refl

/-- Moves compose. -/
theorem Moves.trans {a b c : ConfigClass p} (h : Moves α a b) (h' : Moves α b c) : Moves α a c :=
  Relation.ReflTransGen.trans h h'

/-- The inverse of a move is a move. -/
theorem isMove_symm {x x' : HomotopyClass p} (h : HomotopyClass.IsMove α x x') :
    HomotopyClass.IsMove α x' x := by
  rcases h with ⟨hα, ⟨g, rfl⟩ | ⟨i, hi, k, u, y, hk, hy, hu, rfl, rfl⟩⟩
  · exact ⟨hα, Or.inl ⟨g⁻¹, by simp [mul_assoc]⟩⟩
  · have hy' : HomotopyClass.sublinkHom i.succAboveEmb ((↑y⁻¹ : HomotopyClass p)) = 1 := by
      have := congrArg (HomotopyClass.sublinkHom i.succAboveEmb) y.inv_mul
      rwa [map_mul, hy, mul_one, map_one] at this
    refine ⟨hα, Or.inr ⟨i, hi, ↑y * k * ↑y⁻¹, u, y⁻¹, by simp [map_mul, hk, hy, hy'], hy', ?_, rfl, ?_⟩⟩
    · simpa [map_mul, hk, hy, hy'] using hu
    · simp [mul_assoc]

/-- Moves go back. -/
theorem Moves.symm {a b : ConfigClass p} (h : Moves α a b) : Moves α b a := by
  unfold Moves at h ⊢
  generalize (classEquiv p).symm a = x, (classEquiv p).symm b = y at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h ih => exact (Relation.ReflTransGen.single (isMove_symm h)).trans ih

/-- A conjugation is a move. -/
theorem Moves.conj (hα : ∀ i, IsEscapeArc p i (α i)) (g a : ConfigClass p) :
    Moves α a (g * a * g⁻¹) :=
  Relation.ReflTransGen.single ⟨hα, Or.inl
    ⟨Units.map (classEquiv p).symm.toMonoidHom (toUnits g), by simp⟩⟩

/-- A partial conjugation, for classes of configurations. -/
theorem Moves.partialConj (hα : ∀ j, IsEscapeArc p j (α j)) {i : Fin (n + 1)} {k y : ConfigClass p}
    (hk : restrictHom i.succAboveEmb k = 1) (hy : restrictHom i.succAboveEmb y = 1)
    (τ : ConfigClass (i.succAboveEmb.trans p)) :
    Moves α (k * insertHom (hα i) τ) (y * k * y⁻¹ * insertHom (hα i) τ) := by
  have hr : ∀ a : ConfigClass p, HomotopyClass.sublinkHom i.succAboveEmb ((classEquiv p).symm a) =
      (classEquiv _).symm (restrictHom i.succAboveEmb a) := fun a => by
    obtain ⟨x, rfl⟩ := (classEquiv p).surjective a
    rw [restrictHom_classEquiv, MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply]
  refine Relation.ReflTransGen.single ⟨hα, Or.inr ⟨i, hα i, (classEquiv p).symm k,
    (classEquiv p).symm (insertHom (hα i) τ), Units.map (classEquiv p).symm.toMonoidHom (toUnits y),
    by rw [hr, hk, map_one], by simp [hr, hy], ?_, map_mul _ _ _, by simp [map_mul]⟩⟩
  rw [hr, map_mul, hk, one_mul, restrictHom_insertHom]
  obtain ⟨θ, rfl⟩ := (classEquiv _).surjective τ
  obtain ⟨u, hu⟩ := exists_isStraightInsertion (hα i) θ
  rw [insertHom_classEquiv (hα i) hu, MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply]
  exact hu

variable {i : Fin (n + 1)}

/-- Deleting the inserted strand gives the class of the others. -/
theorem restrictHom_insertClass {R : Path ((centres p i, 0) : ℂ × ℝ) (centres p i, 1)}
    {D : Config (centres (i.succAboveEmb.trans p))} (hR : ∀ t, R t ∈ D.free) :
    restrictHom i.succAboveEmb (Config.insertClass R D hR) = ConfigClass.mk D := by
  rw [← Config.mk_squeeze D, Config.insertClass, restrictHom_mk]
  exact congrArg ConfigClass.mk (Config.insertFree_restrict _ _)

/-- An escape arc as a path. -/
def arcPath {β : C(I, ℂ)} (hβ : IsEscapeArc p i β) : Path (centres p i) (β 1) where
  toFun := β
  source' := hβ.1
  target' := rfl

/-- An escape arc avoids the other points. -/
theorem arcPath_mem {β : C(I, ℂ)} (hβ : IsEscapeArc p i β) (t : I) :
    arcPath hβ t ∈ otherFree p i :=
  ⟨mem_closedBall_zero_iff.2 (norm_le_one_of_isEscapeArc hβ t),
    fun ⟨k, hk, e⟩ => hβ.2.2.2.2 k hk t e.symm⟩

/-- Straight insertion along an arc is the detour along it. -/
theorem insertHom_eq_detourClass {β : C(I, ℂ)} (hβ : IsEscapeArc p i β)
    (D : Config (centres (i.succAboveEmb.trans p))) (hD : ∀ j t, ‖(D.path j t).1‖ < 1) :
    insertHom hβ (ConfigClass.mk D) =
      detourClass D (arcPath hβ) (detour_mem hβ.2.1 (arcPath_mem hβ) hD) := by
  obtain ⟨c, ⟨hci, hcK⟩, hc⟩ := exists_isInserted hβ (ConfigClass.mk D)
  set E : Config (centres (i.succAboveEmb.trans p)) :=
    c.restrict i.succAbove Fin.succAbove_right_injective with hE
  have hEn : ∀ j t, ‖(E.path j t).1‖ < 1 ∧ (E.path j t).1 ∉ range β :=
    fun j t => hcK _ (Fin.succAbove_ne i j) t
  have hED : E.Homotopic D := by
    refine ConfigClass.mk_eq_mk_iff.1 ?_
    rw [← restrictHom_insertHom hβ (ConfigClass.mk D), ← hc]
    rfl
  obtain ⟨hv, hver⟩ := detourClass_eq_vertical (D := E) (arcPath_mem hβ)
    (fun j t => (hEn j t).2) (detour_mem hβ.2.1 (arcPath_mem hβ) fun j t => (hEn j t).1)
  rw [← detourClass_congr hED hβ.2.1 (arcPath_mem hβ) (fun j t => (hEn j t).1) hD, hver, ← hc,
    Config.mk_eq_insertClass c (R := c.path i) (D := E) (fun t => rfl) (fun j t => rfl)
      fun t => c.path_mem_free _ _ (fun j => Fin.succAbove_ne i j) t]
  refine Config.insertClass_congr ?_
  have hsub : ({centres p i} : Set ℂ) ×ˢ Icc (0 : ℝ) 1 ⊆ E.free := fun x hx =>
    Config.mem_free_of_notMem (W := range β) (fun j t => (hEn j t).2)
      ⟨(mem_singleton_iff.1 hx.1).symm ▸ Metric.ball_subset_closedBall (centres_mem_ball p i),
        hx.2⟩ ⟨0, hβ.1.trans (mem_singleton_iff.1 hx.1).symm⟩
  exact Path.HomotopicIn.of_convex ((convex_singleton _).prod (convex_Icc 0 1)) hsub
    (fun t => ⟨hci t, (c.mem i t).2⟩) fun t => vertical_mem zero_le_one t

namespace Star

variable (S : Star p)

/-- The constant loop beside strands off a ray is a conjugate of straight insertion along a given
arc. -/
theorem exists_rayConj {β : C(I, ℂ)} (hβ : IsEscapeArc p i β) :
    ∃ (w : ℂ) (g : ConfigClass p), ‖w‖ = 1 ∧ segment ℝ (centres p i) w ⊆ S.ray i ∧
      restrictHom i.succAboveEmb g = 1 ∧
      ∀ (O : Config (centres (i.succAboveEmb.trans p))),
        (∀ j t, ‖(O.path j t).1‖ < 1 ∧ (O.path j t).1 ∉ segment ℝ (centres p i) w) →
        ∀ h, loopInsert O (Path.refl (base p i)) h =
          g * insertHom hβ (ConfigClass.mk O) * g⁻¹ := by
  obtain ⟨ε, hε, hεr, hεs⟩ := S.exists_rayArc i
  have hseg : range (Path.segment (centres p i) (ε 1)) ⊆ S.ray i := by
    rintro _ ⟨s, rfl⟩
    refine hεr ⟨s, ?_⟩
    rw [hεs s, Path.segment_apply, AffineMap.lineMap_apply_module]
  rw [Path.range_segment] at hseg
  have hω : ∀ t, Path.segment (centres p i) (ε 1) t ∈ otherFree p i := fun t => by
    have e : Path.segment (centres p i) (ε 1) t = ε t := by
      rw [hεs t, Path.segment_apply, AffineMap.lineMap_apply_module]
    exact e ▸ arcPath_mem hε t
  obtain ⟨γ, hγ, hconj⟩ := exists_detourClass_conj (i := i) hε.2.1 hβ.2.1 (arcPath_mem hβ) hω
  refine ⟨ε 1, loopConfigClass i γ hγ, hε.2.1, hseg,
    restrictHom_loopConfigClass_eq_one _ (fun ⟨j, hj⟩ => Fin.succAbove_ne i j hj) _ _,
    fun O hO h => ?_⟩
  have hn := fun j t => (hO j t).1
  obtain ⟨hv, hver⟩ := detourClass_eq_vertical (D := O) hω
    (fun j t => by rw [Path.range_segment]; exact (hO j t).2) (detour_mem hε.2.1 hω hn)
  rw [insertHom_eq_detourClass hβ O hn, ← hconj O hn, hver]
  refine Config.insertClass_congr ?_
  have hsub : ({centres p i} : Set ℂ) ×ˢ Icc (0 : ℝ) 1 ⊆ O.free := fun x hx =>
    Config.mem_free_of_notMem (fun j t => (hO j t).2)
      ⟨(mem_singleton_iff.1 hx.1).symm ▸ Metric.ball_subset_closedBall (centres_mem_ball p i),
        hx.2⟩ ((mem_singleton_iff.1 hx.1).symm ▸ left_mem_segment ℝ _ _)
  exact Path.HomotopicIn.of_convex ((convex_singleton _).prod (convex_Icc 0 1)) hsub
    (upPath_mem (fun _ => ⟨rfl, show (base p i).2 ∈ _ by norm_num [base]⟩) subset_rfl)
    fun t => vertical_mem zero_le_one t

variable {S}

/-- The strands of a based system stay in the open disc, off the rays of the other points. -/
theorem IsBased.basePath_notMem_ray {A : Fin (n + 1) → Set (ℂ × ℝ)} (hA : S.IsBased A)
    {j k : Fin (n + 1)} (hjk : j ≠ k) {a : Path (base p j) (base p j)} (ha : ∀ t, a t ∈ A j)
    (t : I) : ‖(basePath j a t).1‖ < 1 ∧ (basePath j a t).1 ∉ S.ray k := by
  rcases basePath_mem (A := A j) ha t with hx | hx
  · exact ⟨mem_ball_zero_iff.1 (hA.subset _ hx).1, hA.notMem_ray j k hjk _ hx⟩
  · exact ⟨(mem_singleton_iff.1 hx.1).symm ▸ mem_ball_zero_iff.1 (centres_mem_ball p _),
      (mem_singleton_iff.1 hx.1).symm ▸ S.centre_notMem_ray hjk⟩

/-- **The change of one loop.**  Conjugating the `i`-th loop of a based system by a loop in its
own set is a chain of moves. -/
theorem moves_update (hα : ∀ j, IsEscapeArc p j (α j)) {A : Fin (n + 1) → Set (ℂ × ℝ)}
    (hA : S.IsBased A) {a a' : ∀ j, Path (base p j) (base p j)} (ha : ∀ j t, a j t ∈ A j)
    (ha' : ∀ j t, a' j t ∈ A j) {i : Fin (n + 1)} {η : Path (base p i) (base p i)}
    (hη : ∀ t, η t ∈ A i) (hne : ∀ j, j ≠ i → a' j = a j)
    (hi : (a' i).HomotopicIn (A i) ((η.trans (a i)).trans η.symm))
    (h : S.IsBased fun j => range (a j)) (h' : S.IsBased fun j => range (a' j)) :
    Moves α (ConfigClass.mk (baseConfig a h)) (ConfigClass.mk (baseConfig a' h')) := by
  obtain ⟨w, g, hw, hwr, hg, hC⟩ := S.exists_rayConj (hα i)
  set O : Config (centres (i.succAboveEmb.trans p)) :=
    (baseConfig a h).restrict i.succAbove Fin.succAbove_right_injective with hOdef
  have hO : ∀ j t, ‖(O.path j t).1‖ < 1 ∧ (O.path j t).1 ∉ segment ℝ (centres p i) w :=
    fun j t => (hA.basePath_notMem_ray (Fin.succAbove_ne i j) (ha _) t).imp_right
      fun h e => h (hwr e)
  have hOP : ∀ j t, (O.path j t).1 ≠ centres p i := fun j t e =>
    (hO j t).2 (e.symm ▸ left_mem_segment ℝ _ _)
  have hAfree : A i ⊆ innerCylinder ∩ O.free := fun x hx =>
    ⟨hA.subset i hx, innerCylinder_subset (hA.subset i hx), fun j t e => by
      rcases basePath_mem (A := A (i.succAbove j)) (ha _) t with hy | hy
      · exact (hA.disjoint _ i (Fin.succAbove_ne i j)).ne_of_mem hy hx e
      · exact hA.notMem_ray i _ (Fin.succAbove_ne i j).symm x hx
          (e ▸ (mem_singleton_iff.1 hy.1).symm ▸ S.centre_mem_ray _)⟩
  have hηf : ∀ t, η t ∈ innerCylinder ∩ O.free := fun t => hAfree (hη t)
  have haf : ∀ t, a i t ∈ innerCylinder ∩ O.free := fun t => hAfree (ha i t)
  have hη' := Path.symm_mem hηf
  have hrf : ∀ t, Path.refl (base p i) t ∈ O.free := fun _ => by simpa using (haf 0).2
  have m : ∀ {x : Path (base p i) (base p i)}, (∀ t, x t ∈ innerCylinder ∩ O.free) →
      ∀ t, basePath i x t ∈ O.free := fun hx => basePath_mem_free hOP fun t => (hx t).2
  have hrefl := basePath_mem_free hOP hrf
  set C₁ := loopInsert O (Path.refl (base p i)) hrefl with hC₁
  set Cη := loopInsert O η (m hηf) with hCη
  set Ca := loopInsert O (a i) (m haf) with hCa
  have hηinv : Cη * C₁⁻¹ * loopInsert O η.symm (m hη') = C₁ := by
    rw [← loopInsert_trans hw hO hηf hη' (m (Path.trans_mem hηf hη'))]
    exact loopInsert_congr hOP (Path.HomotopicIn.trans_symm fun t => (hηf t).2)
  have hX : ConfigClass.mk (baseConfig a h) = Ca :=
    Config.mk_eq_insertClass (R := basePath i (a i)) (D := O) _ (fun t => rfl) (fun j t => rfl) _
  have hX' : ConfigClass.mk (baseConfig a' h') = Cη * C₁⁻¹ * Ca * Cη⁻¹ * C₁ := by
    rw [Config.mk_eq_insertClass (R := basePath i (a' i)) (D := O) _ (fun t => rfl)
      (fun j t => by
        show basePath _ (a' (i.succAbove j)) t = basePath _ (a (i.succAbove j)) t
        rw [hne _ (Fin.succAbove_ne i j)])
      (m fun t => hAfree (ha' i t))]
    have hi' := hi.mono (hAfree.trans inter_subset_right)
    refine (loopInsert_congr hOP hi').trans ?_
    rw [loopInsert_trans hw hO (Path.trans_mem hηf haf) hη' _ (m (Path.trans_mem hηf haf))
        (m hη') hrefl,
      loopInsert_trans hw hO hηf haf _ (m hηf) (m haf) hrefl]
    rw [← eq_inv_mul_iff_mul_eq] at hηinv
    rw [hηinv]
    simp only [← hC₁, ← hCη, ← hCa]
    group
  have hτ : ∀ {x} hx, restrictHom i.succAboveEmb (loopInsert O x hx) = ConfigClass.mk O :=
    fun hx => restrictHom_insertClass hx
  have hC₁g : C₁ = g * insertHom (hα i) (ConfigClass.mk O) * g⁻¹ := hC O hO hrefl
  -- conjugate, conjugate partially, conjugate back
  set U := insertHom (hα i) (ConfigClass.mk O)
  set k := g⁻¹ * (Ca * C₁⁻¹) * g
  set y := g⁻¹ * (Cη * C₁⁻¹) * g
  have hk : restrictHom i.succAboveEmb k = 1 := by simp [k, hg, hτ, hC₁, hCa]
  have hy : restrictHom i.succAboveEmb y = 1 := by simp [y, hg, hτ, hC₁, hCη]
  have h1 : g⁻¹ * Ca * g⁻¹⁻¹ = k * U := by
    simp only [k, hC₁g]; group
  have h2 : g * (y * k * y⁻¹ * U) * g⁻¹ = Cη * C₁⁻¹ * Ca * Cη⁻¹ * C₁ := by
    simp only [y, k, hC₁g]; group
  rw [hX, hX', ← h2]
  exact ((Moves.conj hα g⁻¹ Ca).trans (h1 ▸ Moves.partialConj hα hk hy _)).trans (Moves.conj hα g _)

end Star

end LinkHomotopy

end
