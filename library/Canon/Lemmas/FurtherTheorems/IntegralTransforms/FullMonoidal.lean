import Canon.Lemmas.InfinityCat.EquivalencePreimage
import Canon.Lemmas.InfinityCat.FullSubfamilySegal

/-!
# Full symmetric monoidal subcategories

Let `p` be a symmetric monoidal infinity-category and `P` a set of families of objects that is
closed under the ends of coCartesian edges and contains a family as soon as it contains its
members.  The full part on `P` is a symmetric monoidal infinity-category.

## Main results

* `FurtherTheorems.IntegralTransforms.isSymmetricMonoidal_fullPart`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat

namespace FurtherTheorems.IntegralTransforms

variable {C : SSet.{u}} {p : C ⟶ NFin.{u}} {P : Set (C _⦋0⦌)}

/-- A full part closed under pushforward and detected on members is symmetric monoidal. -/
theorem isSymmetricMonoidal_fullPart (hp : IsSymmetricMonoidal p)
    (hP : IsPushforwardClosed p P)
    (hdet : ∀ (n : ℕ) (x : C _⦋0⦌), p.app _ x = NFin.pt n →
      (∀ i : Fin n, ∃ e : C _⦋1⦌, IsCoCartesianEdge p e ∧ C.δ 1 e = x ∧
        p.app _ e = (NFin.rho n i).edge ∧ C.δ 0 e ∈ P) → x ∈ P) :
    IsSymmetricMonoidal ((InfinityCat.fullSubcomplex C P).ι ≫ p) where
  isCoCartesianFibration := isCoCartesianFibration_fullSubfamily hp.isCoCartesianFibration hP
  segal n := by
    have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
    have hq₀ := hp.isCoCartesianFibration
    have := hq₀.1
    obtain ⟨F, hF, hE⟩ := hp.segal n
    let q := (InfinityCat.fullSubcomplex C P).ι ≫ p
    let j : ∀ m, (fibre q (NFin.pt m) : SSet.{u}) ⟶ (fibre p (NFin.pt m) : SSet.{u}) := fun m =>
      fibreMap (q := p) (InfinityCat.fullSubcomplex C P).ι rfl (NFin.pt m)
    have hj : ∀ {m} (x : (fibre q (NFin.pt m) : SSet.{u}) _⦋0⦌), ((j m).app _ x).1 ∈ P := fun x =>
      (vertex_mem_fullSubcomplex_iff _).1 x.1.2
    choose H hH h₀ h₁ using hF
    have hfib : ∀ {m} (x : (fibre p (NFin.pt m) : SSet.{u}) _⦋0⦌), p.app _ x.1 = NFin.pt m :=
      fun x => (vertex_mem_fibre_iff _ _ _).1 x.2
    -- membership is read on the members
    have e₀ : ∀ i x, C.δ 1 (yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ H i)) = x.1 :=
      fun i x => by rw [δ_one_component, h₀]; rfl
    have e₁ : ∀ i x, C.δ 0 (yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ H i)) =
        ((F i).app _ x).1 := fun i x => by rw [δ_zero_component, h₁]; rfl
    have hHρ : ∀ i x, p.app _ (yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ H i)) =
        (NFin.rho n i).edge := fun i x => by
      rw [← SSet.yonedaEquiv_comp, Category.assoc, (hH i).1, lift_snd_assoc, Category.id_comp,
        Equiv.apply_symm_apply]
    have hiff : ∀ x : (fibre p (NFin.pt n) : SSet.{u}) _⦋0⦌,
        x.1 ∈ P ↔ ∀ i, ((F i).app _ x).1 ∈ P := fun x =>
      ⟨fun hx i => e₁ i x ▸ hP _ ((hH i).2 x) (e₀ i x ▸ hx), fun hx => hdet n _ (hfib x) fun i =>
        ⟨_, (hH i).2 x, e₀ i x, hHρ i x, e₁ i x ▸ hx i⟩⟩
    -- the functors to the members
    let K : ∀ _ : Fin n, (fibre q (NFin.pt n) : SSet.{u}) ⊗ Δ[1] ⟶ C := fun i => j n ▷ Δ[1] ≫ H i
    have hK₀ : ∀ i, ι₀ ≫ K i = j n ≫ (fibre p (NFin.pt n)).ι := fun i =>
      (ι₀_comp_assoc (j n) (H i)).symm.trans (congrArg (j n ≫ ·) (h₀ i))
    have hK₁ : ∀ i, ι₁ ≫ K i = j n ≫ F i ≫ (fibre p (NFin.pt 1)).ι := fun i =>
      (ι₁_comp_assoc (j n) (H i)).symm.trans (congrArg (j n ≫ ·) (h₁ i))
    have hFP : ∀ i x, ((F i).app _ ((j n).app _ x)).1 ∈ P := fun i x => (hiff _).1 (hj x) i
    have hr : ∀ i, Subcomplex.range (K i) ≤ InfinityCat.fullSubcomplex C P := fun i =>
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
      have hK : IsCoCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ K i)) := by
        rw [lift_whiskerRight_assoc, SSet.const_comp]
        exact (hH i).2 _
      exact Set.mem_of_eq_of_mem (s := {e | IsCoCartesianEdge p e}) rfl hK
    · exact (cancel_mono (InfinityCat.fullSubcomplex C P).ι).1 (hK₀ i)
    · exact (cancel_mono (InfinityCat.fullSubcomplex C P).ι).1 (hK₁ i)
    -- they are jointly an equivalence
    let A : SSet.{u} := fibre p (NFin.pt 1)
    let π : ∀ i : Fin n, (∏ᶜ fun _ : Fin n => A) ⟶ A := fun i => Pi.π (fun _ : Fin n => A) i
    let T : Set ((∏ᶜ fun _ : Fin n => A) _⦋0⦌) := {z | ∀ i, ((π i).app _ z).1 ∈ P}
    have : Quasicategory C := SSet.quasicategory_of_innerFibration p
    have hT : ∀ {a b : (∏ᶜ fun _ : Fin n => A) _⦋0⦌} (g : Edge a b), IsInvertibleEdge g →
        a ∈ T → b ∈ T := fun {a b} g hg ha i => by
      have hg' := (hg.map (π i)).map (fibre p (NFin.pt 1)).ι
      have h := hP _ (isCoCartesianEdge_of_isInvertibleEdge hq₀.1 _
        ((isInvertibleEdge_iff_edge _).1 hg'))
      rw [Edge.src_eq, Edge.tgt_eq] at h
      exact h (ha i)
    have hEe := hE.fullMap (P := {x | (Pi.lift F).app _ x ∈ T}) rfl fun a b g hg hb => by
      have := hE.2.1
      obtain ⟨I⟩ := hg.nonempty_invStruct
      exact hT I.inv ⟨_, _, ⟨I.invHomId⟩, ⟨I.homInvId⟩⟩ hb
    set E := fullMap (P := {x | (Pi.lift F).app _ x ∈ T}) (Q := T) (Pi.lift F) fun _ hx => hx
    have hπ : ∀ i, Pi.lift F ≫ π i = F i := fun i => Pi.lift_π F i
    have hS : {x : (fibre p (NFin.pt n) : SSet.{u}) _⦋0⦌ | x.1 ∈ P} =
        {x | (Pi.lift F).app _ x ∈ T} := Set.ext fun x => (hiff x).trans
      (forall_congr' fun i => iff_of_eq (congrArg (fun φ => (φ.app (op ⦋0⦌) x).1 ∈ P) (hπ i).symm))
    obtain ⟨θ, hθ, hθ'⟩ : ∃ θ : (fibre q (NFin.pt n) : SSet.{u}) ⟶
        (InfinityCat.fullSubcomplex _ {x | (Pi.lift F).app _ x ∈ T} : SSet.{u}),
        IsIso θ ∧ θ ≫ (InfinityCat.fullSubcomplex _ _).ι ≫ (fibre p (NFin.pt n)).ι =
          (fibre q (NFin.pt n)).ι ≫ (InfinityCat.fullSubcomplex C P).ι :=
      hS ▸ exists_isIso_fibre_fullSubfamily p P (NFin.pt n)
    let V := InfinityCat.fullSubcomplex (∏ᶜ fun _ : Fin n => A) T
    let m : ∀ _ : Fin n, (V : SSet.{u}) ⟶ (fibre q (NFin.pt 1) : SSet.{u}) := fun i =>
      Subcomplex.lift (Subcomplex.lift (V.ι ≫ π i ≫ (fibre p (NFin.pt 1)).ι)
        (range_le_fullSubcomplex _ fun x => (vertex_mem_fullSubcomplex_iff (P := T) _).1 x.2 i))
        (range_le_fibre _ _ _ (by
          refine (Category.assoc _ _ _).symm.trans ?_
          rw [Subcomplex.lift_ι, Category.assoc, Category.assoc, fibre_ι_comp, comp_const,
            comp_const]))
    have : IsIso (Pi.lift m) := by
      refine isIso_pi_lift_of_bijective _ m (fun d x y h => ?_) fun d z => ?_
      · refine Subtype.ext (pi_obj_ext _ _ _ fun i => Subtype.ext ?_)
        exact congrArg (fun w => w.1.1) (h i)
      · obtain ⟨k⟩ := d
        let y : (∏ᶜ fun _ : Fin n => A).obj (op k) :=
          SSet.yonedaEquiv (Pi.lift fun i => SSet.yonedaEquiv.symm ((j 1).app _ (z i)))
        have hy : ∀ i, (π i).app _ y = (j 1).app _ (z i) := fun i => by
          rw [← SSet.yonedaEquiv_comp, Pi.lift_π, Equiv.apply_symm_apply]
        refine ⟨⟨y, fun v i => ?_⟩, fun i => Subtype.ext (Subtype.ext
          (congrArg Subtype.val (hy i) :))⟩
        have h : (π i).app _ ((∏ᶜ fun _ : Fin n => A).map v.op y) =
            A.map v.op ((j 1).app _ (z i)) :=
          (NatTrans.naturality_apply (π i) v.op y).trans (congrArg (A.map v.op) (hy i))
        exact Set.mem_of_eq_of_mem (congrArg Subtype.val h :) ((z i).1.2 v)
    have hθj : θ ≫ (InfinityCat.fullSubcomplex _ _).ι = j n := by
      rw [← cancel_mono (fibre p (NFin.pt n)).ι, Category.assoc]
      exact hθ'
    have hG : Pi.lift G = θ ≫ E ≫ Pi.lift m := by
      refine Pi.hom_ext _ _ fun i => ?_
      rw [Pi.lift_π, Category.assoc, Category.assoc, Pi.lift_π]
      refine (cancel_mono (fibre q (NFin.pt 1)).ι).1
        ((cancel_mono (InfinityCat.fullSubcomplex C P).ι).1 ?_)
      refine Eq.trans (b := j n ≫ F i ≫ (fibre p (NFin.pt 1)).ι) rfl ?_
      refine Eq.symm (Eq.trans (b := θ ≫ (E ≫ V.ι) ≫ π i ≫ (fibre p (NFin.pt 1)).ι) rfl ?_)
      rw [show E ≫ V.ι = _ from fullMap_ι _ _, Category.assoc, reassoc_of% (hπ i), reassoc_of% hθj]
    rw [hG]
    exact hEe.iso_comp_iso (asIso θ) (asIso (Pi.lift m))

end FurtherTheorems.IntegralTransforms
