import Canon.Lemmas.FurtherNotions.FilledBordism.ClassUnique.FamilyClass
import Canon.Lemmas.FurtherNotions.FilledBordism.ClassUnique.HalfIntervals
import Canon.Lemmas.FurtherNotions.FilledBordism.ClassUnique.SameManifold

/-!
# Bordisms with the same 4-manifold have the same class

A closed bordism is cut at a height inside its first interval and at one inside its last interval.
If the first interval ends before the last one starts, the class of the bordism depends only on the
4-manifold between the two heights.

## Main result

* `FurtherNotions.hom_eq_of_same_manifold`: the statement.
-/

open Bundle Module Set Function CategoryTheory Opposite Simplicial HigherBord HigherCat
open HigherCat.NUpleSimplicialSpace
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions

variable {X Q : Type} [TopologicalSpace X] [TopologicalSpace Q]
  [MulAction (Matrix.rotationGroup 4) Q] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 4)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 4)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 4)) E]
  {p p' : (((PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj (1 : ℕ)).obj
    (op (ClosedCells.index 3 ⦋1⦌))) _⦋0⦌} {r : ℕ}
  {σ σ' : StrSimplex (EuclideanSpace ℝ (Fin 4)) E (r + 1) 4 4
    (fun i => (ClosedCells.index 3 ⦋1⦌ i).len) 0}

/-- The half of a closed bordism lies strictly between the intervals of the first three
directions. -/
theorem mem_Ioo_of_isClosed (hp : ClosedCells.IsClosed 3
      (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4) p)
    (hσ : σ.I = p.1.1) (htr : GraphInf.IsTransverse σ.I σ.graphInf)
    (hG : p.1.2 0 = σ.graphInf ∩ GraphInf.halfSpace _ E 4 0)
    {y : (Fin (r + 1) → ℝ) × (Fin 4 → ℝ)} (hy : y ∈ bordismPoints σ.toPBordSimplex)
    (h0 : 0 ≤ wallCoord (r + 1) 4 y) {i : Fin 4} (hi : (i : ℕ) < 3) :
    y.2 i ∈ Ioo ((p.1.1 i).b 0 (ExtSimplex.vertex 0))
      ((p.1.1 i).a (Fin.last _) (ExtSimplex.vertex 0)) := by
  have h (t) : y.2 i ∉ Icc ((σ.I i).a t (ExtSimplex.vertex 0))
      ((σ.I i).b t (ExtSimplex.vertex 0)) := by
    refine notMem_Icc_of_notMem_Ioo htr (fun y hy h0 => ?_) hy h0
    obtain ⟨z, hz, hzy⟩ := (mem_bordismPoints_iff σ).1 hy
    have hzp : z ∈ p.1.2 0 := hG.ge ⟨hz, by
      rw [GraphInf.halfSpace, mem_ofPred_eq, hzy]
      exact h0.trans_eq (firstCoord_apply y.1)⟩
    have := notMem_Ioo_of_hasUnitFaces (k := 3) (m := 1) hp hzp hi t
    rw [hσ]
    rw [hzy] at this
    exact this
  have hb := σ.subset_box _ hy i
  rw [hσ] at h hb
  exact ⟨not_le.1 fun h' => h 0 ⟨hb.1.le, h'⟩, not_le.1 fun h' => h (Fin.last _) ⟨h', hb.2.le⟩⟩

variable [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 4)) E] {pr : Q → X}
  {φ : Q → (orthonormalFrameBundle 4 E).TotalSpace} {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H} {W : Manifold.OrientedManifold.{0} I}
  {j j' : W.carrier → (Fin (r + 1) → ℝ) × (Fin 4 → ℝ)} {a b : ℝ}

/-- **Bordisms with the same 4-manifold have the same class.**  The closed bordisms `p` and `p'` have
the same intervals, and agree over these.  They are cut at the height `a`, inside the first
interval, and at the height `b`, inside the last one, which starts after the first has ended.  If
the parts between are the same oriented 4-manifold `W`, and the points of `W` at the two heights are
the same in both, then `p` and `p'` have the same class. -/
theorem hom_eq_of_same_manifold [CompactSpace W.carrier]
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 4 :
      Matrix.rotationGroup 4 →* Matrix.orthogonalGroup (Fin 4) ℝ) pr φ)
    (hp : ClosedCells.IsClosed 3 (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4) p)
    (hp' : ClosedCells.IsClosed 3 (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4) p')
    (hI : p'.1.1 = p.1.1)
    (hends : ∀ (v : Fin 2) (z : GraphInf (EuclideanSpace ℝ (Fin 4)) E 4 0),
      z.1.1.2.1 3 ∈ Ioo ((p.1.1 3).a v (ExtSimplex.vertex 0))
        ((p.1.1 3).b v (ExtSimplex.vertex 0)) → (z ∈ p'.1.2 0 ↔ z ∈ p.1.2 0))
    (hσ : σ.I = p.1.1) (hσ' : σ'.I = p.1.1) (htr : GraphInf.IsTransverse σ.I σ.graphInf)
    (htr' : GraphInf.IsTransverse σ'.I σ'.graphInf)
    (hG : p.1.2 0 = σ.graphInf ∩ GraphInf.halfSpace _ E 4 0)
    (hG' : p'.1.2 0 = σ'.graphInf ∩ GraphInf.halfSpace _ E 4 0)
    (hj : ContMDiff I 𝓘(ℝ, (Fin (r + 1) → ℝ) × (Fin 4 → ℝ)) ∞ j) (hji : Function.Injective j)
    (hjd : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, (Fin (r + 1) → ℝ) × (Fin 4 → ℝ)) j x))
    (hj' : ContMDiff I 𝓘(ℝ, (Fin (r + 1) → ℝ) × (Fin 4 → ℝ)) ∞ j') (hji' : Function.Injective j')
    (hjd' : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, (Fin (r + 1) → ℝ) × (Fin 4 → ℝ)) j' x))
    (ha : a ∈ Ioo ((p.1.1 3).a (0 : Fin 2) (ExtSimplex.vertex 0))
      ((p.1.1 3).b (0 : Fin 2) (ExtSimplex.vertex 0)))
    (hb : b ∈ Ioo ((p.1.1 3).a (1 : Fin 2) (ExtSimplex.vertex 0))
      ((p.1.1 3).b (1 : Fin 2) (ExtSimplex.vertex 0)))
    (hle : (p.1.1 3).b (0 : Fin 2) (ExtSimplex.vertex 0) ≤
      (p.1.1 3).a (1 : Fin 2) (ExtSimplex.vertex 0))
    (hjr : range j = {y | y ∈ bordismPoints σ.toPBordSimplex ∧ 0 ≤ wallCoord (r + 1) 4 y ∧
      heightCoord (r + 1) 3 y ∈ Icc a b})
    (hjr' : range j' = {y | y ∈ bordismPoints σ'.toPBordSimplex ∧ 0 ≤ wallCoord (r + 1) 4 y ∧
      heightCoord (r + 1) 3 y ∈ Icc a b})
    (hend : ∀ w, (j w).2 3 = a ∨ (j w).2 3 = b → j' w = j w)
    (hpos : ∀ w, HasPositiveFrameAt φ σ.graphInf W.orientation j w)
    (hpos' : ∀ w, HasPositiveFrameAt φ σ'.graphInf W.orientation j' w)
    {x y : (closedCells 3 (n := 1) (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4)).Obj}
    (hs ht hs' ht') :
    ClosedCells.hom (x := x) (y := y) hp hs ht = ClosedCells.hom hp' hs' ht' := by
  have hk (i : Fin 4) : (ClosedCells.index 3 ⦋1⦌ i).len = 1 := by fin_cases i <;> rfl
  obtain ⟨a₀, ha₀⟩ : ∃ t, (p.1.1 3).a (0 : Fin 2) (ExtSimplex.vertex 0) = t := ⟨_, rfl⟩
  obtain ⟨b₀, hb₀⟩ : ∃ t, (p.1.1 3).b (0 : Fin 2) (ExtSimplex.vertex 0) = t := ⟨_, rfl⟩
  obtain ⟨a₁, ha₁⟩ : ∃ t, (p.1.1 3).a (1 : Fin 2) (ExtSimplex.vertex 0) = t := ⟨_, rfl⟩
  obtain ⟨b₁, hb₁⟩ : ∃ t, (p.1.1 3).b (1 : Fin 2) (ExtSimplex.vertex 0) = t := ⟨_, rfl⟩
  rw [ha₀, hb₀] at ha
  rw [ha₁, hb₁] at hb
  rw [hb₀, ha₁] at hle
  obtain ⟨m₀, hm₀⟩ := exists_between ha.1
  obtain ⟨m₁, hm₁⟩ := exists_between hb.2
  obtain ⟨δ, hδ, hδ'⟩ := exists_between (lt_min (sub_pos.2 ha.2) (sub_pos.2 hb.1))
  obtain ⟨hδ₀, hδ₁⟩ := lt_min_iff.1 hδ'
  let J₃ : IntSimplex 1 0 := IntSimplex.constPair 0 a₀ m₀ m₁ b₁ hm₀.1 hm₁.2 (by linarith)
    (by linarith)
  let J : ∀ i : Fin 4, IntSimplex (ClosedCells.index 3 ⦋1⦌ i).len 0 := Function.update p.1.1 3 J₃
  have hJ₃ : J 3 = J₃ := Function.update_self ..
  have hJi (i : Fin 4) (hi : i ≠ 3) : J i = p.1.1 i := Function.update_of_ne hi ..
  have h3 (i : Fin 4) (hi : i ≠ 3) : (i : ℕ) < 3 := by omega
  have hJp : ∀ t : Fin 2, (p.1.1 3).a t (ExtSimplex.vertex 0) ≤ J₃.a t (ExtSimplex.vertex 0) ∧
      J₃.b t (ExtSimplex.vertex 0) ≤ (p.1.1 3).b t (ExtSimplex.vertex 0) := Fin.forall_fin_two.2
    ⟨⟨ha₀.le, (hm₀.2.trans ha.2).le.trans_eq hb₀.symm⟩,
      ⟨ha₁.trans_le (hb.1.trans hm₁.1).le, hb₁.ge⟩⟩
  have hbox {τ : StrSimplex (EuclideanSpace ℝ (Fin 4)) E (r + 1) 4 4
      (fun i => (ClosedCells.index 3 ⦋1⦌ i).len) 0} (hτ : τ.I = p.1.1)
      {z : GraphInf (EuclideanSpace ℝ (Fin 4)) E 4 0} (hz : z ∈ τ.graphInf)
      (h : z.1.1.2.1 3 ∈ Iic (a + δ) ∪ Ici (b - δ)) :
      ∃ v : Fin 2, z.1.1.2.1 3 ∈ Ioo ((p.1.1 3).a v (ExtSimplex.vertex 0))
        ((p.1.1 3).b v (ExtSimplex.vertex 0)) := by
    obtain ⟨y, hy, hyz⟩ := exists_mem_bordismPoints τ hz
    have h' := τ.subset_box _ hy 3
    rw [hτ] at h'
    rw [← hyz] at h ⊢
    obtain h | h := h
    · exact ⟨0, h'.1, lt_of_le_of_lt h (lt_of_lt_of_eq (by linarith) hb₀.symm)⟩
    · exact ⟨1, lt_of_lt_of_le (lt_of_eq_of_lt ha₁ (by linarith)) h, h'.2⟩
  have hO {q : (((PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj (1 : ℕ)).obj
        (op (ClosedCells.index 3 ⦋1⦌))) _⦋0⦌} {τ : StrSimplex (EuclideanSpace ℝ (Fin 4)) E (r + 1)
          4 4 (fun i => (ClosedCells.index 3 ⦋1⦌ i).len) 0}
      (hq : ClosedCells.IsClosed 3 (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4) q)
      (hqI : q.1.1 = p.1.1) (hτ : τ.I = p.1.1) (htr : GraphInf.IsTransverse τ.I τ.graphInf)
      (hG : q.1.2 0 = τ.graphInf ∩ GraphInf.halfSpace _ E 4 0) :
      ∀ y ∈ bordismPoints τ.toPBordSimplex, 0 ≤ wallCoord (r + 1) 4 y → ∀ i : Fin 4, (i : ℕ) < 3 →
        y.2 i ∈ Ioo ((p.1.1 i).b 0 (ExtSimplex.vertex 0))
          ((p.1.1 i).a (Fin.last _) (ExtSimplex.vertex 0)) := fun y hy h0 i hi => by
    have := mem_Ioo_of_isClosed hq (hτ.trans hqI.symm) htr hG hy h0 hi
    rwa [hqI] at this
  obtain ⟨ε, hεI, hε₀, hε₁, hεO⟩ := exists_family_of_same_manifold hφ hk htr htr' (J := J)
    (fun i t => by
      rw [hσ]
      obtain rfl | hi := eq_or_ne i 3
      · rw [hJ₃]
        exact hJp t
      · rw [hJi i hi]
        exact ⟨le_rfl, le_rfl⟩)
    (fun i => by
      rw [hσ]
      obtain rfl | hi := eq_or_ne i 3
      · rw [hJ₃]
        exact ⟨ha₀.symm, hb₁.symm⟩
      · rw [hJi i hi]
        exact ⟨rfl, rfl⟩)
    hj hji hjd hj' hji' hjd' hδ (by linarith)
    (by rw [hσ]; exact ha₀.trans_le ha.1.le)
    (by rw [hσ]; exact (by linarith : a + δ ≤ b₀).trans_eq hb₀.symm)
    (by rw [hσ]; exact ha₁.trans_le (by linarith))
    (by rw [hσ]; exact hb.2.le.trans_eq hb₁.symm)
    (by rw [hJ₃]; exact hm₀.2) (by rw [hJ₃]; exact hm₁.1) hjr hjr'
    (fun z h0 h => by
      constructor
      · intro hz
        obtain ⟨v, hv⟩ := hbox hσ' hz h
        exact (hG.le ((hends v z hv).1 (hG'.ge ⟨hz, h0⟩))).1
      · intro hz
        obtain ⟨v, hv⟩ := hbox hσ hz h
        exact (hG'.le ((hends v z hv).2 (hG.ge ⟨hz, h0⟩))).1) hend
    (fun y hy h0 i hi => by rw [hJi i hi]; exact hO hp rfl hσ htr hG y hy h0 i (h3 i hi))
    (fun y hy h0 i hi => by rw [hJi i hi]; exact hO hp' hI hσ' htr' hG' y hy h0 i (h3 i hi))
    hpos hpos'
  rw [← hG] at hε₀ hεO
  rw [← hG'] at hε₁
  have hε₃ : ε.1.1 3 = J₃.spatial fun _ => 0 :=
    (congrFun hεI 3).trans (congrArg (IntSimplex.spatial _) hJ₃)
  have hεi (i : Fin 4) (hi : (i : ℕ) < 3) : ε.1.1 i = (p.1.1 i).spatial fun _ => 0 :=
    (congrFun hεI i).trans (congrArg (IntSimplex.spatial _) (hJi i (by rintro rfl; exact hi.false)))
  refine hom_eq_of_family hp hp' hs ht hs' ht' (b₀ := m₀) (a₁ := m₁)
    ((hm₀.2.trans ha.2).le.trans_eq hb₀.symm) (ha₁.trans_le (hb.1.trans hm₁.1).le) ε hI hεi
    (fun s => ?_) (fun s => ?_) (funext fun β => ?_) (funext fun β => ?_) (fun z hz i hi t ht => ?_)
    fun z hz => hεO z fun h => ?_
  · rw [hε₃]
    exact ⟨ha₀.symm, rfl⟩
  · rw [hε₃]
    exact ⟨rfl, hb₁.symm⟩
  · rw [Subsingleton.elim β 0, hε₀]
  · rw [Subsingleton.elim β 0, hε₁]
  · have hzi : z.1.1.2.1 i ∈ Ioo ((p.1.1 i).b 0 (ExtSimplex.vertex 0))
        ((p.1.1 i).a (Fin.last _) (ExtSimplex.vertex 0)) := by
      by_cases hzJ : z.1.1.2.1 ∈ gapBox J
      · have h : z.1.1.2.1 i ∈ Ioo ((J i).b 0 (ExtSimplex.vertex 0))
          ((J i).a (Fin.last _) (ExtSimplex.vertex 0)) := hzJ i trivial
        rwa [hJi i (by rintro rfl; exact hi.false)] at h
      · obtain ⟨h, h0⟩ := hG.le ((hεO z hzJ).1 hz)
        obtain ⟨y, hy, hyz⟩ := exists_mem_bordismPoints σ h
        have hy₂ : y.2 = z.1.1.2.1 := congrArg (fun w => w.2.1) hyz
        exact hy₂ ▸ hO hp rfl hσ htr hG y hy (le_trans h0 ((congrArg (fun w => w.1 0) hyz).ge.trans
          (firstCoord_apply y.1).ge)) i hi
    rw [hεi i hi] at ht
    change z.1.1.2.1 i ∈ Ioo ((p.1.1 i).a t (ExtSimplex.map _ z.1.1.2.2))
      ((p.1.1 i).b t (ExtSimplex.map _ z.1.1.2.2)) at ht
    rw [ExtSimplex.eq_vertex_zero (ExtSimplex.map _ _)] at ht
    obtain rfl | rfl : t = 0 ∨ t = Fin.last _ := by
      have := hk i
      simp only [Fin.ext_iff, Fin.val_zero, Fin.val_last]
      omega
    · exact ht.2.not_gt hzi.1
    · exact ht.1.not_gt hzi.2
  · have h₃ : z.1.1.2.1 3 ∈ Ioo ((J 3).b 0 (ExtSimplex.vertex 0))
        ((J 3).a (Fin.last _) (ExtSimplex.vertex 0)) := h 3 trivial
    rw [hJ₃] at h₃
    exact hz.elim (fun h => h.not_gt h₃.1) fun h => h.not_gt h₃.2

end FurtherNotions
