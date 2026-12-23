/-
Comparisons of full simplicial subsets of Kan complexes.
-/
import Canon.Lemmas.HigherCat.FullSubcomplexLoops
import Canon.Lemmas.HigherCat.NerveEquivalence
import Canon.Lemmas.InfinityCat.ComponentsProduct
import Canon.Lemmas.InfinityCat.NerveFullSubcategory

/-!
# Maps compared on parts of Kan complexes

A map of Kan complexes restricts to a weak equivalence between the part over a union of path
components and that union when it is one.  A fully faithful functor into a groupoid, followed by a
weak equivalence, is a weak equivalence onto the components it reaches.  So a map of Kan complexes
that on the nerve of a category agrees up to homotopy, after a weak equivalence, with a map of
this kind is a weak equivalence of the parts reached.

## Main results

* `HigherCat.isWeakEquivalence_restrictFull_preimage`
* `HigherCat.isWeakEquivalence_liftFull_nerveMap_comp`
* `HigherCat.isWeakEquivalence_restrictFull_of_homotopy`
-/

universe v u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open InfinityCat

noncomputable section

namespace HigherCat

variable {X Y Z M : SSet.{u}}

/-- Homotopic maps are weak equivalences together. -/
theorem isWeakEquivalence_iff_of_homotopy {f f' : X ⟶ Y}
    (H : X ⊗ Δ[1] ⟶ Y) (h₀ : SSet.ι₀ ≫ H = f) (h₁ : SSet.ι₁ ≫ H = f') :
    IsWeakEquivalence f ↔ IsWeakEquivalence f' := by
  refine forall_congr' fun W ↦ forall_congr' fun _ ↦ Iff.of_eq (congrArg Function.Bijective ?_)
  funext g
  obtain ⟨g, rfl⟩ := Quot.exists_rep g
  exact (HomotopyClass.mk_eq_of_homotopy (homotopyMk (H ≫ g) (by rw [← Category.assoc, h₀])
    (by rw [← Category.assoc, h₁])))

/-- Homotopic maps into a full simplicial subset are weak equivalences onto it together. -/
theorem isWeakEquivalence_liftFull_iff_of_homotopy {f f' : X ⟶ Y} {T : Set (Y _⦋0⦌)}
    (hf : ∀ v, f.app _ v ∈ T) (hf' : ∀ v, f'.app _ v ∈ T) (H : X ⊗ Δ[1] ⟶ Y)
    (h₀ : SSet.ι₀ ≫ H = f) (h₁ : SSet.ι₁ ≫ H = f') :
    IsWeakEquivalence (liftFull f hf) ↔ IsWeakEquivalence (liftFull f' hf') := by
  have hH : ∀ w, H.app _ w ∈ T := by
    rintro ⟨v, t⟩
    obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective t
    match i with
    | 0 =>
      refine Set.mem_of_eq_of_mem ?_ (hf v)
      exact ConcreteCategory.congr_hom (NatTrans.congr_app h₀ (op ⦋0⦌)) v
    | 1 =>
      refine Set.mem_of_eq_of_mem ?_ (hf' v)
      exact ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op ⦋0⦌)) v
  refine isWeakEquivalence_iff_of_homotopy (liftFull H hH) ?_ ?_ <;>
    rw [← cancel_mono (fullSubcomplex Y T).ι] <;>
    simp only [Category.assoc, SSet.Subcomplex.lift_ι]
  exacts [h₀, h₁]

/-- The points in the components reached by a map. -/
def reached (g : M ⟶ X) : Set (X _⦋0⦌) :=
  {x | ∃ v, SSet.π₀.mk (g.app _ v) = SSet.π₀.mk x}

/-- A map lands in what it reaches. -/
theorem app_mem_reached (g : M ⟶ X) (v : M _⦋0⦌) : g.app _ v ∈ reached g :=
  ⟨v, rfl⟩

/-- What is reached is a union of components. -/
theorem reached_closed (g : M ⟶ X) : ∀ x ∈ reached g, ∀ x',
    SSet.π₀.mk x = SSet.π₀.mk x' → x' ∈ reached g :=
  fun _ ⟨v, hv⟩ _ h ↦ ⟨v, hv.trans h⟩

/-- Homotopic maps reach the same components. -/
theorem reached_eq_of_homotopy {g g' : M ⟶ X} (H : M ⊗ Δ[1] ⟶ X) (h₀ : SSet.ι₀ ≫ H = g)
    (h₁ : SSet.ι₁ ≫ H = g') : reached g = reached g' := by
  have h : ∀ v, SSet.π₀.mk (g.app _ v) = SSet.π₀.mk (g'.app _ v) := fun v ↦ by
    simpa only [SSet.mapπ₀_mk] using
      InfinityCat.mapπ₀_eq_of_homotopy (homotopyMk H h₀ h₁) (SSet.π₀.mk v)
  exact Set.ext fun x ↦ exists_congr fun v ↦ by rw [h v]

/-- A map takes what is reached to what the composite reaches. -/
theorem app_mem_reached_comp (g : M ⟶ X) (f : X ⟶ Y) :
    ∀ x ∈ reached g, f.app _ x ∈ reached (g ≫ f) :=
  fun x ⟨v, hv⟩ ↦ ⟨v, by
    exact (SSet.mapπ₀_mk f _).symm.trans ((congrArg (SSet.mapπ₀ f) hv).trans (SSet.mapπ₀_mk f _))⟩

/-- A weak equivalence detects what is reached. -/
theorem reached_eq_preimage {p : X ⟶ Y} (hp : IsWeakEquivalence p) (g : M ⟶ X) :
    reached g = p.app _ ⁻¹' reached (g ≫ p) := by
  refine Set.ext fun x ↦ exists_congr fun v ↦ ⟨fun h ↦ ?_, fun h ↦ hp.bijective_mapπ₀.1 ?_⟩
  · exact (SSet.mapπ₀_mk p _).symm.trans ((congrArg (SSet.mapπ₀ p) h).trans (SSet.mapπ₀_mk p _))
  · exact (SSet.mapπ₀_mk p _).trans (Eq.trans h (SSet.mapπ₀_mk p _).symm)

variable [SSet.KanComplex X] [SSet.KanComplex Y] [SSet.KanComplex Z]

/-- A weak equivalence restricts to one over a union of components. -/
theorem isWeakEquivalence_restrictFull_preimage {f : X ⟶ Y} (hf : IsWeakEquivalence f)
    {S : Set (X _⦋0⦌)} {T : Set (Y _⦋0⦌)}
    (hT : ∀ y ∈ T, ∀ y', SSet.π₀.mk y = SSet.π₀.mk y' → y' ∈ T)
    (hS : ∀ x, x ∈ S ↔ f.app _ x ∈ T) :
    IsWeakEquivalence (restrictFull f fun x ↦ (hS x).1) := by
  have := kanComplex_stdSimplex_zero.{u}
  refine isWeakEquivalence_restrictFull f _ (fun x _ x' _ e ↦ hf.bijective_mapπ₀.1 e)
    (fun y hy ↦ ?_) fun x _ ↦ ?_
  · obtain ⟨z, hz⟩ := hf.bijective_mapπ₀.2 (SSet.π₀.mk y)
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective z
    rw [SSet.mapπ₀_mk] at hz
    exact ⟨x, (hS x).2 (hT y hy _ hz.symm), hz⟩
  · exact isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_id _)
      (isWeakEquivalence_id _) hf _ _

omit [SSet.KanComplex X] [SSet.KanComplex Y] [SSet.KanComplex Z] in
/-- **A fully faithful functor into a groupoid followed by a weak equivalence** is one onto the
components it reaches. -/
theorem isWeakEquivalence_liftFull_nerveMap_comp {C D : Type u} [Category.{v} C]
    [Groupoid.{v} D] (Φ : C ⥤ D) [Φ.Full] [Φ.Faithful] {Y : SSet.{max u v}} [SSet.KanComplex Y]
    {ψ : nerve D ⟶ Y}
    (hψ : IsWeakEquivalence ψ) (T : Set (Y _⦋0⦌))
    (hT : ∀ y ∈ T, ∀ y', SSet.π₀.mk y = SSet.π₀.mk y' → y' ∈ T)
    (hmem : ∀ v, (nerveMap Φ ≫ ψ).app _ v ∈ T)
    (hsurj : ∀ y ∈ T, ∃ v, SSet.π₀.mk ((nerveMap Φ ≫ ψ).app _ v) = SSet.π₀.mk y) :
    IsWeakEquivalence (liftFull (nerveMap Φ ≫ ψ) hmem) := by
  have : SSet.KanComplex (nerve D) := kanComplex_nerve_of_groupoid D
  let P : ObjectProperty D := fun d ↦ ψ.app (op ⦋0⦌) (nerveEquiv.symm d) ∈ T
  let Φ' : C ⥤ P.FullSubcategory := P.lift Φ fun c ↦ Set.mem_of_eq_of_mem
    (congrArg (ψ.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl :
      nerveEquiv.symm (Φ.obj c) = (nerveMap Φ).app (op ⦋0⦌) (nerveEquiv.symm c)))
    (hmem (nerveEquiv.symm c))
  have : Φ'.EssSurj := ⟨fun d ↦ by
    obtain ⟨v, hv⟩ := hsurj _ d.property
    obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq (nerve D) (hψ.bijective_mapπ₀.1
      (a₁ := SSet.π₀.mk ((nerveMap Φ).app _ v))
      (a₂ := SSet.π₀.mk (nerveEquiv.symm d.obj))
      ((SSet.mapπ₀_mk _ _).trans (hv.trans (SSet.mapπ₀_mk _ _).symm)))
    exact ⟨nerveEquiv v, ⟨P.fullyFaithfulι.preimageIso
      (Groupoid.isoEquivHom _ _ |>.symm (nerve.homEquiv e))⟩⟩⟩
  have : Φ'.IsEquivalence := {}
  have hP : ∀ v, v ∈ nerveVertices P ↔ ψ.app (op ⦋0⦌) v ∈ T := fun v ↦
    Iff.of_eq (congrArg (fun w ↦ ψ.app (op ⦋0⦌) w ∈ T) (nerveEquiv.symm_apply_apply v))
  let q := restrictFull ψ fun v ↦ (hP v).1
  have e : liftFull (nerveMap Φ ≫ ψ) hmem = nerveMap Φ' ≫ nerveToFull P ≫ q := by
    rw [← cancel_mono (fullSubcomplex Y T).ι, SSet.Subcomplex.lift_ι]
    simp only [Category.assoc, q, restrictFull_ι]
    exact congrArg (nerveMap Φ' ≫ ·) (((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ ψ) (nerveToFull_ι P))).symm)
  rw [e]
  exact (isWeakEquivalence_nerveMap_of_isEquivalence Φ').comp
    ((@isWeakEquivalence_of_isIso _ _ (nerveToFull P)
      ⟨fullToNerve P, nerveToFull_fullToNerve P, fullToNerve_nerveToFull P⟩).comp
      (isWeakEquivalence_restrictFull_preimage hψ hT hP))

omit [SSet.KanComplex X] in
/-- **Transfer along a homotopy.** If `g` is a weak equivalence onto `S`, `p` one of `Y` with `Z`,
and `g ≫ f ≫ p` is homotopic to a weak equivalence onto `T`, then `f` is one of `S` with the
part over `T`. -/
theorem isWeakEquivalence_restrictFull_of_homotopy {f : X ⟶ Y} {p : Y ⟶ Z} {g : M ⟶ X}
    {h : M ⟶ Z} {S : Set (X _⦋0⦌)} {T : Set (Z _⦋0⦌)} (hp : IsWeakEquivalence p)
    (hT : ∀ z ∈ T, ∀ z', SSet.π₀.mk z = SSet.π₀.mk z' → z' ∈ T)
    (hfS : ∀ x ∈ S, f.app _ x ∈ p.app _ ⁻¹' T) (hgS : ∀ v, g.app _ v ∈ S)
    (hg : IsWeakEquivalence (liftFull g hgS)) (hhT : ∀ v, h.app _ v ∈ T)
    (hh : IsWeakEquivalence (liftFull h hhT)) (H : M ⊗ Δ[1] ⟶ Z)
    (h₀ : SSet.ι₀ ≫ H = g ≫ f ≫ p) (h₁ : SSet.ι₁ ≫ H = h) :
    IsWeakEquivalence (restrictFull (T := p.app _ ⁻¹' T) f hfS) := by
  have hcomp : IsWeakEquivalence (liftFull g hgS ≫ restrictFull (T := p.app _ ⁻¹' T) f hfS ≫
      restrictFull (T := T) p fun _ hy ↦ hy) := by
    have hk : ∀ v, (g ≫ f ≫ p).app _ v ∈ T := fun v ↦ hfS _ (hgS v)
    have e : liftFull g hgS ≫ restrictFull (T := p.app _ ⁻¹' T) f hfS ≫
        restrictFull (T := T) p (fun _ hy ↦ hy) = liftFull (g ≫ f ≫ p) hk := by
      rw [← cancel_mono (fullSubcomplex Z T).ι]
      simp only [Category.assoc, restrictFull_ι, restrictFull_ι_assoc, SSet.Subcomplex.lift_ι,
        SSet.Subcomplex.lift_ι_assoc]
    exact e ▸ (isWeakEquivalence_liftFull_iff_of_homotopy hk hhT H h₀ h₁).2 hh
  exact (isWeakEquivalence_restrictFull_preimage hp hT fun _ ↦ Iff.rfl).of_comp_right
    (hg.of_comp_left hcomp)

omit [SSet.KanComplex X] in
/-- **Transfer along a homotopy, on what is reached.** -/
theorem isWeakEquivalence_restrictFull_reached {f : X ⟶ Y} {p : Y ⟶ Z} {g : M ⟶ X} {h : M ⟶ Z}
    (hp : IsWeakEquivalence p) (hg : IsWeakEquivalence (liftFull g (app_mem_reached g)))
    (hh : IsWeakEquivalence (liftFull h (app_mem_reached h))) (H : M ⊗ Δ[1] ⟶ Z)
    (h₀ : SSet.ι₀ ≫ H = g ≫ f ≫ p) (h₁ : SSet.ι₁ ≫ H = h) :
    IsWeakEquivalence (restrictFull f (app_mem_reached_comp g f)) := by
  have e : reached (g ≫ f) = p.app _ ⁻¹' reached h :=
    (reached_eq_preimage hp (g ≫ f)).trans (congrArg (p.app _ ⁻¹' ·)
      (((congrArg reached (Category.assoc g f p))).trans (reached_eq_of_homotopy H h₀ h₁)))
  have key : ∀ (T : Set (Y _⦋0⦌)) (hf : ∀ x ∈ reached g, f.app _ x ∈ T),
      T = p.app _ ⁻¹' reached h → IsWeakEquivalence (restrictFull f hf) := by
    rintro _ hf rfl
    exact isWeakEquivalence_restrictFull_of_homotopy hp (reached_closed h) hf (app_mem_reached g)
      hg (app_mem_reached h) hh H h₀ h₁
  exact key _ _ e

omit [SSet.KanComplex X] [SSet.KanComplex Y] [SSet.KanComplex Z] in
/-- An isomorphism of sources does not change what is reached. -/
theorem isWeakEquivalence_liftFull_isIso_comp (i : X ⟶ M) [IsIso i] {g : M ⟶ Y}
    (hg : IsWeakEquivalence (liftFull g (app_mem_reached g))) :
    IsWeakEquivalence (liftFull (i ≫ g) (app_mem_reached (i ≫ g))) := by
  have e : reached (i ≫ g) = reached g := Set.ext fun y ↦
    ⟨fun ⟨v, hv⟩ ↦ ⟨i.app _ v, hv⟩, fun ⟨w, hw⟩ ↦ ⟨(inv i).app _ w, by
      refine Eq.trans (congrArg SSet.π₀.mk ?_) hw
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.inv_hom_id_assoc i g)
        (op ⦋0⦌)) w⟩⟩
  have key : ∀ (T : Set (Y _⦋0⦌)) (hT : ∀ v, (i ≫ g).app _ v ∈ T), T = reached g →
      IsWeakEquivalence (liftFull (i ≫ g) hT) := by
    rintro _ hT rfl
    exact (isWeakEquivalence_of_isIso i).comp hg
  exact key _ _ e

omit [SSet.KanComplex X] [SSet.KanComplex Y] [SSet.KanComplex Z] in
/-- A fully faithful functor into a groupoid followed by a weak equivalence is one onto what it
reaches. -/
theorem isWeakEquivalence_liftFull_reached_nerveMap_comp {C D : Type u} [Category.{v} C]
    [Groupoid.{v} D] (Φ : C ⥤ D) [Φ.Full] [Φ.Faithful] {Y : SSet.{max u v}} [SSet.KanComplex Y]
    {ψ : nerve D ⟶ Y} (hψ : IsWeakEquivalence ψ) :
    IsWeakEquivalence (liftFull (nerveMap Φ ≫ ψ) (app_mem_reached (nerveMap Φ ≫ ψ))) :=
  isWeakEquivalence_liftFull_nerveMap_comp Φ hψ _ (reached_closed _) _ fun _ hy ↦ hy

end HigherCat

end
