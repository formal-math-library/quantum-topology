import Canon.Lemmas.InfinityCat.TensorUnitTransport
import Canon.Lemmas.InfinityCat.CoCartesianTransformationUnique
import Canon.Lemmas.InfinityCat.EquivalenceCalculus

/-!
# Transport along fold maps of families of pairs

In a symmetric monoidal infinity-category a functor to pairs gives, by transport along the fold
map, a functor to objects.  Up to natural equivalence it depends only on the two members, it is
symmetric and associative in them, and a symmetric monoidal functor commutes with it.

## Main results

* `InfinityCat.IsSymmetricMonoidal.exists_family_of_members`: families with given members.
* `InfinityCat.IsSymmetricMonoidal.areNaturallyEquivalent_fold_congr`,
  `areNaturallyEquivalent_fold_comm`, `areNaturallyEquivalent_fold_assoc`.
* `InfinityCat.IsSymMonFunctor.areNaturallyEquivalent_transport`: symmetric monoidal functors
  commute with transport.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {C D : SSet.{u}} {p : C ⟶ NFin.{u}} {q : D ⟶ NFin.{u}} {A : SSet.{u}}

/-- There is a family with given members. -/
theorem IsSymmetricMonoidal.exists_family_of_members (hp : IsSymmetricMonoidal p) {n : ℕ}
    {G : Fin n → ((fibre p (NFin.pt n) : SSet.{u}) ⟶ fibre p (NFin.pt 1))}
    (hG : ∀ i, IsAssociatedFunctor p (NFin.rho n i) (G i))
    (Q : Fin n → (A ⟶ fibre p (NFin.pt 1))) :
    ∃ W : A ⟶ fibre p (NFin.pt n), ∀ i, AreNaturallyEquivalent (W ≫ G i) (Q i) := by
  have hq := hp.isCoCartesianFibration
  have := hq.1
  have : Quasicategory (fibre p (NFin.pt.{u} 1) : SSet.{u}) := quasicategory_fibre _ _
  obtain ⟨G', hG', -, -, Φ, -, hΦ⟩ := hp.segal n
  refine ⟨Pi.lift Q ≫ Φ, fun i => ?_⟩
  refine (((hG i).areNaturallyEquivalent hq rfl (hG' i)).comp_left _).trans ?_
  simpa using AreNaturallyEquivalent.comp_left (hΦ.comp_right (Pi.π _ i)) (Pi.lift Q)

variable {W W' : A ⟶ fibre p (NFin.pt 2)}
  {F F' G₀ G₁ G₀' G₁' : (fibre p (NFin.pt 2) : SSet.{u}) ⟶ fibre p (NFin.pt 1)}

/-- The value of the fold depends only on the members. -/
theorem IsSymmetricMonoidal.areNaturallyEquivalent_fold_congr (hp : IsSymmetricMonoidal p)
    (hF : IsAssociatedFunctor p (NFin.fold 2) F) (hF' : IsAssociatedFunctor p (NFin.fold 2) F')
    (hG₀ : IsAssociatedFunctor p (NFin.rho 2 0) G₀)
    (hG₁ : IsAssociatedFunctor p (NFin.rho 2 1) G₁)
    (hG₀' : IsAssociatedFunctor p (NFin.rho 2 0) G₀')
    (hG₁' : IsAssociatedFunctor p (NFin.rho 2 1) G₁')
    (h₀ : AreNaturallyEquivalent (W ≫ G₀) (W' ≫ G₀'))
    (h₁ : AreNaturallyEquivalent (W ≫ G₁) (W' ≫ G₁')) :
    AreNaturallyEquivalent (W ≫ F) (W' ≫ F') := by
  have hq := hp.isCoCartesianFibration
  have := hq.1
  have : Quasicategory (fibre p (NFin.pt.{u} 1) : SSet.{u}) := quasicategory_fibre _ _
  have hW : AreNaturallyEquivalent W W' := by
    refine hp.areNaturallyEquivalent_of_rho (G := ![G₀, G₁])
      (fun i => by fin_cases i <;> assumption) fun i => ?_
    fin_cases i
    exacts [h₀.trans ((hG₀'.areNaturallyEquivalent hq rfl hG₀).comp_left W'),
      h₁.trans ((hG₁'.areNaturallyEquivalent hq rfl hG₁).comp_left W')]
  exact (hW.comp_right F).trans ((hF.areNaturallyEquivalent hq rfl hF').comp_left W')

/-- The fold is symmetric. -/
theorem IsSymmetricMonoidal.areNaturallyEquivalent_fold_comm (hp : IsSymmetricMonoidal p)
    (hF : IsAssociatedFunctor p (NFin.fold 2) F) (hG₀ : IsAssociatedFunctor p (NFin.rho 2 0) G₀)
    (hG₁ : IsAssociatedFunctor p (NFin.rho 2 1) G₁)
    (h₀ : AreNaturallyEquivalent (W' ≫ G₀) (W ≫ G₁))
    (h₁ : AreNaturallyEquivalent (W' ≫ G₁) (W ≫ G₀)) :
    AreNaturallyEquivalent (W' ≫ F) (W ≫ F) := by
  have hq := hp.isCoCartesianFibration
  have := hq.1
  have : Quasicategory (fibre p (NFin.pt.{u} 1) : SSet.{u}) := quasicategory_fibre _ _
  let p' : C ⟶ nerve FinPtd.{u} := p
  have : Quasicategory (fibre p' (nerveEquiv.symm (FinPtd.of.{u} 1)) : SSet.{u}) :=
    quasicategory_fibre p _
  let s : FinPtd.of.{u} 2 ⟶ FinPtd.of 2 := fun i => some i.rev
  obtain ⟨S, hS⟩ : ∃ S : (fibre p (NFin.pt 2) : SSet.{u}) ⟶ fibre p (NFin.pt 2),
      IsAssociatedFunctor p (nerve.edgeMk (C := FinPtd.{u}) s) S :=
    IsAssociatedFunctor.exists_of_isCoCartesianFibration hq _
  have hW : AreNaturallyEquivalent W' (W ≫ S) := by
    refine hp.areNaturallyEquivalent_of_rho (G := ![G₀, G₁])
      (fun i => by fin_cases i <;> assumption) fun i => ?_
    fin_cases i
    exacts [h₀.trans ((hS.areNaturallyEquivalent_comp hq
        (by funext i; fin_cases i <;> rfl) hG₀ hG₁).symm.comp_left W),
      h₁.trans ((hS.areNaturallyEquivalent_comp hq
        (by funext i; fin_cases i <;> rfl) hG₁ hG₀).symm.comp_left W)]
  exact (hW.comp_right F).trans ((hS.areNaturallyEquivalent_comp hq
    (by funext i; fin_cases i <;> rfl) hF hF).comp_left W)

/-- **The fold is associative**: for pairs `(x, y)`, `(xy, z)`, `(y, z)` and `(x, yz)` the folds
of the second and the fourth agree. -/
theorem IsSymmetricMonoidal.areNaturallyEquivalent_fold_assoc (hp : IsSymmetricMonoidal p)
    (hF : IsAssociatedFunctor p (NFin.fold 2) F) (hG₀ : IsAssociatedFunctor p (NFin.rho 2 0) G₀)
    (hG₁ : IsAssociatedFunctor p (NFin.rho 2 1) G₁)
    {W₁ W₂ W₃ W₄ : A ⟶ fibre p (NFin.pt 2)}
    (h₂₀ : AreNaturallyEquivalent (W₂ ≫ G₀) (W₁ ≫ F))
    (h₂₁ : AreNaturallyEquivalent (W₂ ≫ G₁) (W₃ ≫ G₁))
    (h₃₀ : AreNaturallyEquivalent (W₃ ≫ G₀) (W₁ ≫ G₁))
    (h₄₀ : AreNaturallyEquivalent (W₄ ≫ G₀) (W₁ ≫ G₀))
    (h₄₁ : AreNaturallyEquivalent (W₄ ≫ G₁) (W₃ ≫ F)) :
    AreNaturallyEquivalent (W₂ ≫ F) (W₄ ≫ F) := by
  have hq := hp.isCoCartesianFibration
  have := hq.1
  have : Quasicategory (fibre p (NFin.pt.{u} 1) : SSet.{u}) := quasicategory_fibre _ _
  let p' : C ⟶ nerve FinPtd.{u} := p
  have : Quasicategory (fibre p' (nerveEquiv.symm (FinPtd.of.{u} 1)) : SSet.{u}) :=
    quasicategory_fibre p _
  choose P hP using fun i => IsAssociatedFunctor.exists_of_isCoCartesianFibration hq
    (NFin.rho.{u} 3 i)
  obtain ⟨F₃, hF₃⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hq (NFin.fold.{u} 3)
  obtain ⟨V, hV⟩ := hp.exists_family_of_members hP ![W₁ ≫ G₀, W₁ ≫ G₁, W₃ ≫ G₁]
  let m₀ : FinPtd.of.{u} 3 ⟶ FinPtd.of 2 := ![some 0, some 0, some 1]
  let m₁ : FinPtd.of.{u} 3 ⟶ FinPtd.of 2 := ![some 0, some 1, some 1]
  let p₀ : FinPtd.of.{u} 3 ⟶ FinPtd.of 2 := ![some 0, some 1, none]
  let p₁ : FinPtd.of.{u} 3 ⟶ FinPtd.of 2 := ![none, some 0, some 1]
  have ex : ∀ m : FinPtd.of.{u} 3 ⟶ FinPtd.of 2,
      ∃ S : (fibre p (NFin.pt 3) : SSet.{u}) ⟶ fibre p (NFin.pt 2),
        IsAssociatedFunctor p (nerve.edgeMk (C := FinPtd.{u}) m) S :=
    fun _ => IsAssociatedFunctor.exists_of_isCoCartesianFibration hq _
  obtain ⟨A₀, hA₀⟩ := ex m₀
  obtain ⟨A₁, hA₁⟩ := ex m₁
  obtain ⟨Q₀, hQ₀⟩ := ex p₀
  obtain ⟨Q₁, hQ₁⟩ := ex p₁
  -- the two pairs of neighbours
  have hW₁ : AreNaturallyEquivalent (V ≫ Q₀) W₁ := by
    refine hp.areNaturallyEquivalent_of_rho (G := ![G₀, G₁])
      (fun i => by fin_cases i <;> assumption) fun i => ?_
    fin_cases i
    exacts [((hQ₀.areNaturallyEquivalent_comp hq (by funext i; fin_cases i <;> rfl) hG₀
        (hP 0)).comp_left V).trans (hV 0),
      ((hQ₀.areNaturallyEquivalent_comp hq (by funext i; fin_cases i <;> rfl) hG₁
        (hP 1)).comp_left V).trans (hV 1)]
  have hW₃ : AreNaturallyEquivalent (V ≫ Q₁) W₃ := by
    refine hp.areNaturallyEquivalent_of_rho (G := ![G₀, G₁])
      (fun i => by fin_cases i <;> assumption) fun i => ?_
    fin_cases i
    exacts [((hQ₁.areNaturallyEquivalent_comp hq (by funext i; fin_cases i <;> rfl) hG₀
        (hP 1)).comp_left V).trans ((hV 1).trans h₃₀.symm),
      ((hQ₁.areNaturallyEquivalent_comp hq (by funext i; fin_cases i <;> rfl) hG₁
        (hP 2)).comp_left V).trans (hV 2)]
  -- the two bracketings
  obtain ⟨H₀, hH₀⟩ : ∃ S : (fibre p (NFin.pt 3) : SSet.{u}) ⟶ fibre p (NFin.pt 1),
      IsAssociatedFunctor p (nerve.edgeMk (C := FinPtd.{u}) (p₀ ≫ FinPtd.fold 2)) S :=
    IsAssociatedFunctor.exists_of_isCoCartesianFibration hq _
  obtain ⟨H₁, hH₁⟩ : ∃ S : (fibre p (NFin.pt 3) : SSet.{u}) ⟶ fibre p (NFin.pt 1),
      IsAssociatedFunctor p (nerve.edgeMk (C := FinPtd.{u}) (p₁ ≫ FinPtd.fold 2)) S :=
    IsAssociatedFunctor.exists_of_isCoCartesianFibration hq _
  have hW₂ : AreNaturallyEquivalent W₂ (V ≫ A₀) := by
    refine hp.areNaturallyEquivalent_of_rho (G := ![G₀, G₁])
      (fun i => by fin_cases i <;> assumption) fun i => ?_
    fin_cases i
    · refine h₂₀.trans ((hW₁.symm.comp_right F).trans ?_)
      exact ((hQ₀.areNaturallyEquivalent_comp hq rfl hF hH₀).trans
        (hA₀.areNaturallyEquivalent_comp hq (by funext i; fin_cases i <;> rfl) hG₀
          hH₀).symm).comp_left V
    · exact h₂₁.trans ((hV 2).symm.trans ((hA₀.areNaturallyEquivalent_comp hq
        (by funext i; fin_cases i <;> rfl) hG₁ (hP 2)).symm.comp_left V))
  have hW₄ : AreNaturallyEquivalent W₄ (V ≫ A₁) := by
    refine hp.areNaturallyEquivalent_of_rho (G := ![G₀, G₁])
      (fun i => by fin_cases i <;> assumption) fun i => ?_
    fin_cases i
    · exact h₄₀.trans ((hV 0).symm.trans ((hA₁.areNaturallyEquivalent_comp hq
        (by funext i; fin_cases i <;> rfl) hG₀ (hP 0)).symm.comp_left V))
    · refine h₄₁.trans ((hW₃.symm.comp_right F).trans ?_)
      exact ((hQ₁.areNaturallyEquivalent_comp hq rfl hF hH₁).trans
        (hA₁.areNaturallyEquivalent_comp hq (by funext i; fin_cases i <;> rfl) hG₁
          hH₁).symm).comp_left V
  refine (hW₂.comp_right F).trans (AreNaturallyEquivalent.trans ?_ (hW₄.comp_right F).symm)
  exact ((hA₀.areNaturallyEquivalent_comp hq (by funext i; fin_cases i <;> rfl) hF hF₃).trans
    (hA₁.areNaturallyEquivalent_comp hq (by funext i; fin_cases i <;> rfl) hF hF₃).symm).comp_left V

/-- **Symmetric monoidal functors commute with transport.** -/
theorem IsSymMonFunctor.areNaturallyEquivalent_transport {Φ : C ⟶ D}
    (hΦ : IsSymMonFunctor p q Φ) (hq : IsCoCartesianFibration q) {s t : NFin.{u} _⦋0⦌}
    {f : Edge s t} {φs : (fibre p s : SSet.{u}) ⟶ fibre q s}
    (hφs : φs ≫ (fibre q s).ι = (fibre p s).ι ≫ Φ) {φt : (fibre p t : SSet.{u}) ⟶ fibre q t}
    (hφt : φt ≫ (fibre q t).ι = (fibre p t).ι ≫ Φ)
    {T : (fibre p s : SSet.{u}) ⟶ fibre p t} (hT : IsAssociatedFunctor p f T)
    {T' : (fibre q s : SSet.{u}) ⟶ fibre q t} (hT' : IsAssociatedFunctor q f T') :
    AreNaturallyEquivalent (φs ≫ T') (T ≫ φt) := by
  obtain rfl : φs = fibreMap Φ hΦ.1 s :=
    (cancel_mono _).1 (hφs.trans (Subcomplex.lift_ι _ _).symm)
  obtain rfl : φt = fibreMap Φ hΦ.1 t :=
    (cancel_mono _).1 (hφt.trans (Subcomplex.lift_ι _ _).symm)
  exact hT.areNaturallyEquivalent_fibreMap hq Φ hΦ.1 hΦ.2 hT'

end InfinityCat
