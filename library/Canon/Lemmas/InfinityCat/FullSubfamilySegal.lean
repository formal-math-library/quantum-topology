import Canon.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.FullSubfamily
import Canon.Lemmas.InfinityCat.PiLift

/-!
# Full subfamilies of symmetric monoidal infinity-categories

Let `p` be a symmetric monoidal infinity-category whose fibre over `n` points is, by functors
associated to the `ρ^i`, the product of its fibres over one point.  A set of objects closed
under the ends of coCartesian edges that contains an object as soon as it contains all its
members spans a symmetric monoidal full subcategory, with a symmetric monoidal inclusion.

## Main results

* `InfinityCat.isSymmetricMonoidal_fullSubfamily`
* `InfinityCat.isSymMonFunctor_fullSubfamily_ι`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {C : SSet.{u}} {p : C ⟶ NFin.{u}} {P : Set (C _⦋0⦌)}

/-- A full subfamily that is closed under pushforward and detected on members is symmetric
monoidal. -/
theorem isSymmetricMonoidal_fullSubfamily (hp : IsCoCartesianFibration p)
    (hP : IsPushforwardClosed p P)
    (hseg : ∀ n : ℕ, ∃ F : Fin n → ((fibre p (NFin.pt n) : SSet.{u}) ⟶ fibre p (NFin.pt 1)),
      (∀ i, IsAssociatedFunctor p (NFin.rho n i) (F i)) ∧ IsIso (Pi.lift F) ∧
        ∀ x, (∀ i, ((F i).app (op ⦋0⦌) x).1 ∈ P) → x.1 ∈ P) :
    IsSymmetricMonoidal ((fullSubcomplex C P).ι ≫ p) where
  isCoCartesianFibration := isCoCartesianFibration_fullSubfamily hp hP
  segal n := by
    obtain ⟨F, hF, hiso, hdet⟩ := hseg n
    let q := (fullSubcomplex C P).ι ≫ p
    let j : ∀ m, (fibre q (NFin.pt m) : SSet.{u}) ⟶ (fibre p (NFin.pt m) : SSet.{u}) := fun m =>
      fibreMap (q := p) (fullSubcomplex C P).ι rfl (NFin.pt m)
    have hj : ∀ {m} (x : (fibre q (NFin.pt m) : SSet.{u}) _⦋0⦌), ((j m).app _ x).1 ∈ P := fun x =>
      (vertex_mem_fullSubcomplex_iff _).1 x.1.2
    choose H hH h₀ h₁ using hF
    let K : ∀ _ : Fin n, (fibre q (NFin.pt n) : SSet.{u}) ⊗ Δ[1] ⟶ C := fun i => j n ▷ Δ[1] ≫ H i
    have hK₀ : ∀ i, ι₀ ≫ K i = j n ≫ (fibre p (NFin.pt n)).ι := fun i =>
      (ι₀_comp_assoc (j n) (H i)).symm.trans (congrArg (j n ≫ ·) (h₀ i))
    have hK₁ : ∀ i, ι₁ ≫ K i = j n ≫ F i ≫ (fibre p (NFin.pt 1)).ι := fun i =>
      (ι₁_comp_assoc (j n) (H i)).symm.trans (congrArg (j n ≫ ·) (h₁ i))
    have hK : ∀ i x, IsCoCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ K i)) :=
      fun i x => by
        rw [lift_whiskerRight_assoc, SSet.const_comp]
        exact (hH i).2 _
    have hFP : ∀ i x, ((F i).app _ ((j n).app _ x)).1 ∈ P := fun i x => by
      have h := hP _ (hK i x) (by rw [δ_one_component, hK₀]; exact hj x)
      rwa [δ_zero_component, hK₁] at h
    have hr : ∀ i, Subcomplex.range (K i) ≤ fullSubcomplex C P := fun i =>
      range_le_fullSubcomplex (K i) fun y => by
        obtain ⟨x, t⟩ := y
        obtain ⟨b, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
        match b with
        | 0 => exact Set.mem_of_eq_of_mem (congrArg (fun φ => φ.app (op ⦋0⦌) x) (hK₀ i)) (hj x)
        | 1 => exact Set.mem_of_eq_of_mem (congrArg (fun φ => φ.app (op ⦋0⦌) x) (hK₁ i)) (hFP i x)
    let G : Fin n → ((fibre q (NFin.pt n) : SSet.{u}) ⟶ fibre q (NFin.pt 1)) := fun i =>
      Subcomplex.lift (Subcomplex.lift (j n ≫ F i ≫ (fibre p (NFin.pt 1)).ι)
        (range_le_fullSubcomplex _ (hFP i)))
        (range_le_fibre _ _ _ (by
          refine (Category.assoc _ _ _).symm.trans ?_
          rw [Subcomplex.lift_ι, Category.assoc, Category.assoc, fibre_ι_comp, comp_const,
            comp_const]))
    refine ⟨G, fun i => ⟨Subcomplex.lift (K i) (hr i), ⟨?_, fun x => ?_⟩, ?_, ?_⟩, ?_⟩
    · rw [← Category.assoc, Subcomplex.lift_ι, Category.assoc, (hH i).1, whiskerRight_snd_assoc]
    · refine isCoCartesianEdge_fullSubcomplex_ι_comp p P _ ?_
      exact Set.mem_of_eq_of_mem (s := {e | IsCoCartesianEdge p e}) rfl (hK i x)
    · exact (cancel_mono (fullSubcomplex C P).ι).1 (hK₀ i)
    · exact (cancel_mono (fullSubcomplex C P).ι).1 (hK₁ i)
    have := (isCoCartesianFibration_fullSubfamily hp hP).1
    have := hp.1
    have hb : ∀ d, Function.Bijective fun (x : (fibre p (NFin.pt n) : SSet.{u}).obj d) i =>
        (F i).app d x := fun d => by
      have hπ : ∀ i x, (Pi.π (fun _ : Fin n => (fibre p (NFin.pt 1) : SSet.{u})) i).app d
          ((Pi.lift F).app d x) = (F i).app d x := fun i x =>
        congrArg (fun φ => φ.app d x) (Pi.lift_π F i)
      have h := (isIso_iff_bijective ((Pi.lift F).app d)).1 inferInstance
      refine ⟨fun x y e => h.1 (pi_obj_ext _ _ _ fun i => ?_), fun z => ?_⟩
      · rw [hπ, hπ]; exact congrFun e i
      · obtain ⟨m⟩ := d
        obtain ⟨x, hx⟩ := h.2 (SSet.yonedaEquiv (Pi.lift fun i => SSet.yonedaEquiv.symm (z i)))
        refine ⟨x, funext fun i => (hπ i x).symm.trans ?_⟩
        rw [hx, ← SSet.yonedaEquiv_comp, Pi.lift_π, Equiv.apply_symm_apply]
    have : IsIso (Pi.lift G) := by
      refine isIso_pi_lift_of_bijective _ G (fun d x y hxy => ?_) fun d z => ?_
      · have e : (j n).app d x = (j n).app d y := (hb d).1 (funext fun i =>
          Subtype.ext (congrArg (fun w => w.1.1) (hxy i) :))
        exact Subtype.ext (Subtype.ext (congrArg (fun w => w.1) e :))
      · obtain ⟨x, hx⟩ := (hb d).2 fun i => ⟨(z i).1.1, (z i).2⟩
        have hxP : x.1 ∈ (fullSubcomplex C P).obj d := fun v => by
          refine hdet ((fibre p (NFin.pt n) : SSet.{u}).map v.op x) fun i => ?_
          refine Set.mem_of_eq_of_mem ?_ ((z i).1.2 v)
          rw [NatTrans.naturality_apply, show (F i).app d x = _ from congrFun hx i]
          rfl
        exact ⟨⟨⟨x.1, hxP⟩, x.2⟩, fun i => Subtype.ext (Subtype.ext
          (congrArg (fun w => w.1) (congrFun hx i) :))⟩
    exact isEquivalence_of_isIso_map _

/-- The inclusion of a full subfamily closed under pushforward is symmetric monoidal. -/
theorem isSymMonFunctor_fullSubfamily_ι (hp : IsCoCartesianFibration p)
    (hP : IsPushforwardClosed p P) :
    IsSymMonFunctor ((fullSubcomplex C P).ι ≫ p) p (fullSubcomplex C P).ι :=
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  ⟨rfl, fun _ he => isCoCartesianEdge_of_fullSubfamily hp hP he⟩

end InfinityCat
