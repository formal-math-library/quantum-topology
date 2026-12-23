/-
The first homology of the three-manifold of a Heegaard diagram.
-/
import Canon.Lemmas.FloerAnalysis.BDC.SplittingHomology
import Canon.Lemmas.Links2.HeegaardHomology.CurveClass
import Canon.Published2.HeegaardHomology

/-!
# The first homology of the three-manifold of a Heegaard diagram

For a Heegaard diagram whose circles have dual maps to the circle, the first homology group of the
three-manifold is the quotient of that of the surface by the classes of the circles.

## Main result

* `Published2.HeegaardHomology.nonempty_diagramHomology_equiv`
-/

noncomputable section

universe u

open Set Topology AlgebraicTopology FundamentalGroup Manifold3 FloerAnalysis.BDC

namespace Published2.HeegaardHomology

/-- The abelianised fundamental group is the first homology group, and the classes of closed curves
correspond. -/
theorem exists_homologyEquiv {X : Type u} [TopologicalSpace X] [PathConnectedSpace X] (x₀ : X) :
    ∃ E : Additive (Abelianization (FundamentalGroup X x₀)) ≃+ H1 X, ∀ c : C(Circle, X),
      E (loopCls x₀ c) = (Homology.hurewiczMap (c 1) (fromPath (.mk (circleLoop c)))).toAdd := by
  refine ⟨(MulEquiv.toAdditive (Homology.hurewiczIso x₀)).trans (AddEquiv.additiveMultiplicative _),
    fun c => ?_⟩
  obtain ⟨g, hg⟩ := exists_representsLoop x₀ c
  rw [loopCls_eq hg, hurewiczMap_circleLoop hg]
  rfl

variable {M : Type u} [TopologicalSpace M] [T2Space M] {g : ℕ} {H₁ H₂ : Set M}

/-- **The first homology of a Heegaard diagram** is that of its three-manifold. -/
theorem nonempty_diagramHomology_equiv {α β : Fin g → Circle → M}
    (h : IsHeegaardDiagram g H₁ H₂ α β) (a b : Fin g → C(Circle, ↥(H₁ ∩ H₂)))
    (ha : ∀ i z, (a i z : M) = α i z) (hb : ∀ i z, (b i z : M) = β i z)
    (v w : Fin g → C(↥(H₁ ∩ H₂), Circle))
    (hv : ∀ i k, Circle.degree ((v i).comp (a k)) = if i = k then 1 else 0)
    (hw : ∀ i k, Circle.degree ((w i).comp (b k)) = if i = k then 1 else 0) :
    Nonempty (diagramHomology a b ≃+ H1 M) := by
  have hh := h.isHeegaardSplitting
  obtain ⟨e₁, he₁⟩ := hh.exists_homeomorph_fst
  obtain ⟨e₂, he₂⟩ := hh.exists_homeomorph_snd
  have hS : Surface.IsOfType ↥(H₁ ∩ H₂) g 0 0 := hh.isOfType_inter
  have := hS.pathConnectedSpace
  have hpc : IsPathConnected (handlebody g) := isPathConnected_handlebody g
  have : PathConnectedSpace ↥(handlebody g) := isPathConnected_iff_pathConnectedSpace.1 hpc
  have : PathConnectedSpace ↥H₁ := e₁.symm.surjective.pathConnectedSpace e₁.symm.continuous
  have : PathConnectedSpace ↥H₂ := e₂.symm.surjective.pathConnectedSpace e₂.symm.continuous
  have : PathConnectedSpace M := by
    rw [pathConnectedSpace_iff_univ, ← hh.union_eq_univ]
    exact (isPathConnected_iff_pathConnectedSpace.2 ‹_›).union
      (isPathConnected_iff_pathConnectedSpace.2 ‹_›) hh.inter_nonempty
  obtain ⟨x₀⟩ : Nonempty ↥(H₁ ∩ H₂) := hh.inter_nonempty.to_subtype
  have hdisc₁ : ∀ i, ∃ F : Metric.closedBall (0 : ℂ) 1 → M, Continuous F ∧ range F ⊆ H₁ ∧
      ∀ (z : Metric.closedBall (0 : ℂ) 1) (t : Circle), (z : ℂ) = t → F z = (a i t : M) := fun i =>
    (h.lower_bounds i).elim fun F hF =>
      ⟨F, hF.1.continuous, hF.2.1, fun z t hzt => (hF.2.2.2 z t hzt).trans (ha i t).symm⟩
  have hdisc₂ : ∀ i, ∃ F : Metric.closedBall (0 : ℂ) 1 → M, Continuous F ∧ range F ⊆ H₂ ∧
      ∀ (z : Metric.closedBall (0 : ℂ) 1) (t : Circle), (z : ℂ) = t → F z = (b i t : M) := fun i =>
    (h.upper_bounds i).elim fun F hF =>
      ⟨F, hF.1.continuous, hF.2.1, fun z t hzt => (hF.2.2.2 z t hzt).trans (hb i t).symm⟩
  obtain ⟨hf₁, hk₁⟩ := exists_ker_abMap_eq_closure inter_subset_left e₁
    (fun x => (and_iff_right x.2).trans (he₁ x)) hS x₀ a hdisc₁ v hv
  obtain ⟨hf₂, hk₂⟩ := exists_ker_abMap_eq_closure inter_subset_right e₂
    (fun x => (and_iff_left x.2).trans (he₂ x)) hS x₀ b hdisc₂ w hw
  set f₁ := abMap (ContinuousMap.inclusion (inter_subset_left : H₁ ∩ H₂ ⊆ H₁)) (x := x₀) rfl
  set f₂ := abMap (ContinuousMap.inclusion (inter_subset_right : H₁ ∩ H₂ ⊆ H₂)) (x := x₀) rfl
  let K := f₁.ker ⊔ f₂.ker
  -- the map to the quotient extends over both handlebodies, so over the manifold
  let g₁ := f₁.liftOfSurjective hf₁ ⟨QuotientAddGroup.mk' K, by
    rw [QuotientAddGroup.ker_mk']; exact le_sup_left⟩
  let g₂ := f₂.liftOfSurjective hf₂ ⟨QuotientAddGroup.mk' K, by
    rw [QuotientAddGroup.ker_mk']; exact le_sup_right⟩
  have hg₁ : ∀ z, g₁ (f₁ z) = QuotientAddGroup.mk' K z := fun z =>
    AddMonoidHom.liftOfRightInverse_comp_apply f₁ _ _ ⟨QuotientAddGroup.mk' K, _⟩ z
  have hg₂ : ∀ z, g₂ (f₂ z) = QuotientAddGroup.mk' K z := fun z =>
    AddMonoidHom.liftOfRightInverse_comp_apply f₂ _ _ ⟨QuotientAddGroup.mk' K, _⟩ z
  obtain ⟨F, hF₁, -⟩ := exists_monoidHom_of_agree hh x₀.2
    (A := Multiplicative (Additive (Abelianization (FundamentalGroup _ x₀)) ⧸ K))
    ((AddMonoidHom.toMultiplicativeRight g₁).comp Abelianization.of)
    ((AddMonoidHom.toMultiplicativeRight g₂).comp Abelianization.of) <| MonoidHom.ext fun p => by
      show Multiplicative.ofAdd (g₁ (Additive.ofMul
          (Abelianization.of (FundamentalGroup.map _ _ p)))) =
        Multiplicative.ofAdd (g₂ (Additive.ofMul (Abelianization.of (FundamentalGroup.map _ _ p))))
      rw [← mapOfEq_rfl_apply, ← mapOfEq_rfl_apply]
      exact congrArg Multiplicative.ofAdd
        ((hg₁ (Additive.ofMul (Abelianization.of p))).trans (hg₂ _).symm)
  let G : Additive (Abelianization (FundamentalGroup M (x₀ : M))) →+
      Additive (Abelianization (FundamentalGroup _ x₀)) ⧸ K :=
    MonoidHom.toAdditiveLeft (Abelianization.lift F)
  let ι : C(↥(H₁ ∩ H₂), M) := ⟨Subtype.val, continuous_subtype_val⟩
  let j := abMap ι (x := x₀) rfl
  let k₁ : C(↥H₁, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let k₂ : C(↥H₂, M) := ⟨Subtype.val, continuous_subtype_val⟩
  have hj₁ : j = (abMap k₁ (x := ⟨x₀, x₀.2.1⟩) rfl).comp f₁ := by
    refine AddMonoidHom.ext fun z => ?_
    obtain ⟨p, hp⟩ := QuotientGroup.mk_surjective (Additive.toMul z)
    obtain rfl : z = Additive.ofMul (Abelianization.of p) := congrArg Additive.ofMul hp.symm
    exact congrArg (fun q => Additive.ofMul (Abelianization.of q))
      (DFunLike.congr_fun (mapOfEq_comp
        (ContinuousMap.inclusion (inter_subset_left : H₁ ∩ H₂ ⊆ H₁)) k₁ (x := x₀) rfl rfl
        rfl).symm p)
  have hj₂ : j = (abMap k₂ (x := ⟨x₀, x₀.2.2⟩) rfl).comp f₂ := by
    refine AddMonoidHom.ext fun z => ?_
    obtain ⟨p, hp⟩ := QuotientGroup.mk_surjective (Additive.toMul z)
    obtain rfl : z = Additive.ofMul (Abelianization.of p) := congrArg Additive.ofMul hp.symm
    exact congrArg (fun q => Additive.ofMul (Abelianization.of q))
      (DFunLike.congr_fun (mapOfEq_comp
        (ContinuousMap.inclusion (inter_subset_right : H₁ ∩ H₂ ⊆ H₂)) k₂ (x := x₀) rfl rfl
        rfl).symm p)
  have hGj : ∀ z, G (j z) = QuotientAddGroup.mk' K z := fun z => by
    rw [hj₁]
    obtain ⟨p, hp⟩ := QuotientGroup.mk_surjective (Additive.toMul z)
    obtain rfl : z = Additive.ofMul (Abelianization.of p) := congrArg Additive.ofMul hp.symm
    refine Eq.trans ?_ (hg₁ _)
    exact congrArg Multiplicative.toAdd ((congrArg F (mapOfEq_rfl_apply k₁ _)).trans
      (DFunLike.congr_fun hF₁ _))
  have hjsurj : Function.Surjective j := by
    intro z
    obtain ⟨p, hp⟩ := QuotientGroup.mk_surjective (Additive.toMul z)
    obtain rfl : z = Additive.ofMul (Abelianization.of p) := congrArg Additive.ofMul hp.symm
    induction p using Path.Homotopic.Quotient.ind with | _ l =>
    obtain ⟨q, hq, hql⟩ := hh.exists_path_fst_homotopic l x₀.2.1 x₀.2.1
    obtain ⟨y, hy⟩ := hf₁ (Additive.ofMul (Abelianization.of
      (fromPath (Path.Homotopic.Quotient.mk (q.subtypeMk hq)))))
    refine ⟨y, ((DFunLike.congr_fun hj₁ y).trans (congrArg (abMap k₁ rfl) hy)).trans ?_⟩
    refine congrArg (fun q => Additive.ofMul (Abelianization.of q))
      ((mapOfEq_rfl_apply _ _).trans ?_)
    exact Path.Homotopic.Quotient.eq.2
      (Path.Homotopic.of_forall_eq (fun _ => rfl) (fun _ => rfl) hql)
  -- the kernel is spanned by the classes of the circles
  obtain ⟨E, hE⟩ := exists_homologyEquiv x₀
  obtain ⟨E', -⟩ := exists_homologyEquiv (x₀ : M)
  have hker : j.ker = AddSubgroup.closure (range fun k => loopCls x₀ (Sum.elim a b k)) := by
    rw [← Sum.elim_comp_inl_inr fun k => loopCls x₀ (Sum.elim a b k), Sum.elim_range,
      AddSubgroup.closure_union]
    refine Eq.trans ?_ (congrArg₂ (· ⊔ ·) hk₁ hk₂)
    refine le_antisymm (fun z hz => ?_) (sup_le ?_ ?_)
    · rw [← QuotientAddGroup.ker_mk' (f₁.ker ⊔ f₂.ker), AddMonoidHom.mem_ker, ← hGj,
        AddMonoidHom.mem_ker.1 hz, map_zero]
    · rw [hj₁]
      exact fun z hz => AddMonoidHom.mem_ker.2
        ((congrArg (abMap k₁ rfl) (AddMonoidHom.mem_ker.1 hz)).trans (map_zero _))
    · rw [hj₂]
      exact fun z hz => AddMonoidHom.mem_ker.2
        ((congrArg (abMap k₂ rfl) (AddMonoidHom.mem_ker.1 hz)).trans (map_zero _))
  refine ⟨((QuotientAddGroup.congr _ _ E ?_).symm.trans
    (QuotientAddGroup.quotientKerEquivOfSurjective j hjsurj)).trans E'⟩
  rw [hker, AddMonoidHom.map_closure, ← range_comp]
  exact congrArg AddSubgroup.closure (congrArg range (funext fun k => hE _))

end Published2.HeegaardHomology
