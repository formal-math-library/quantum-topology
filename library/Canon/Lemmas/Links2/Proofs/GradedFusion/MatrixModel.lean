import Canon.Lemmas.FusionMat.Grading
import Canon.Published2.GradedFusion.Grading

/-!
# The grading of the matrix model of a fusion category

In the matrix model of a fusion category over a field the simple objects up to isomorphism are the
labels.  A degree function on the labels is therefore a degree function on the simple objects, and
the homogeneous objects and the grading of the proofs are the official ones.

## Main results

* `Published2.Links.GradedFusion.labelEquiv`: the simple objects are the labels.
* `Published2.Links.GradedFusion.homogeneous_eq_component`: the homogeneous objects.
* `Published2.Links.GradedFusion.exists_grading_eq`: the grading.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits FusionMat TensorCat

namespace Published2.Links.GradedFusion

variable {k : Type v} [Field k] {S : Type u} {G : Type w}

/-- The object of a label has a nonzero identity. -/
theorem id_unitObj_ne_zero (s : S) : 𝟙 (unitObj (k := k) s) ≠ 0 := fun h => by
  have h' := unitObj_smul_id_val s (1 : k) PUnit.unit PUnit.unit
  rw [one_smul, h] at h'
  exact zero_ne_one h'

/-- A nonzero morphism into the object of a label has a section. -/
theorem exists_section {s : S} {X : Obj k S} {f : X ⟶ unitObj s} (hf : f ≠ 0) :
    ∃ g : unitObj s ⟶ X, g ≫ f = 𝟙 _ := by
  obtain ⟨n, l, ι, π, -, -, h⟩ := exists_decomposition X
  obtain ⟨i, hi⟩ : ∃ i, ι i ≫ f ≠ 0 := by
    by_contra! h'
    refine hf ?_
    rw [← Category.id_comp f, ← h, Preadditive.sum_comp]
    exact Finset.sum_eq_zero fun i _ => by rw [Category.assoc, h' i, comp_zero]
  obtain rfl : l i = s := by
    by_contra hne
    exact hi (unitObj_hom_eq_zero hne _)
  have hc := unitObj_end_eq_smul (l i) (ι i ≫ f) PUnit.unit PUnit.unit
  generalize (ι i ≫ f).1 PUnit.unit PUnit.unit = c at hc
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hi (hc.trans (zero_smul k _))
  exact ⟨c⁻¹ • ι i, by rw [Linear.smul_comp, hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]⟩

/-- The object of a label is simple. -/
instance simple_unitObj (s : S) : Simple (unitObj (k := k) s) where
  mono_isIso_iff_nonzero {X} f _ := by
    refine ⟨fun _ h => id_unitObj_ne_zero (k := k) s ?_, fun hf => ?_⟩
    · exact (IsIso.inv_hom_id f).symm.trans ((congrArg (inv f ≫ ·) h).trans comp_zero)
    · obtain ⟨g, hg⟩ := exists_section hf
      exact ⟨g, (cancel_mono f).1 (by rw [Category.assoc, hg, Category.comp_id, Category.id_comp]),
        hg⟩

/-- The simple objects of the matrix model up to isomorphism are the labels. -/
noncomputable def labelEquiv : S ≃ SimpleClass (Obj k S) :=
  .ofBijective (fun s => .mk (unitObj s)) <| by
    constructor
    · intro s t h
      obtain ⟨e⟩ := Quotient.exact h
      by_contra hne
      refine id_unitObj_ne_zero (k := k) s ?_
      have h0 : e.hom = 0 := unitObj_hom_eq_zero hne _
      rw [← e.hom_inv_id, h0, zero_comp]
    · rintro ⟨X, hX⟩
      obtain ⟨n, l, ι, π, -, -, h⟩ := exists_decomposition X
      obtain ⟨i, hi⟩ : ∃ i, π i ≠ 0 := by
        by_contra! h'
        refine id_nonzero X ?_
        rw [← h]
        exact Finset.sum_eq_zero fun i _ => by rw [h' i, zero_comp]
      obtain ⟨g, hg⟩ := exists_section hi
      have := SplitMono.mono ⟨π i, hg⟩
      have : IsIso g := isIso_of_mono_of_nonzero fun h0 => id_unitObj_ne_zero (k := k) (l i) <| by
        rw [← hg, h0, zero_comp]
      exact ⟨l i, Quotient.sound ⟨asIso g⟩⟩

/-- A simple object is homogeneous of the degree of its class. -/
theorem homogeneous_iff (deg : S → G) (g : G) (X : Obj k S) [Simple X] :
    homogeneous deg g X ↔ (deg ∘ labelEquiv.symm) (SimpleClass.mk X) = g := by
  obtain ⟨s, hs⟩ := labelEquiv.surjective (SimpleClass.mk X)
  obtain ⟨f⟩ := Quotient.exact hs
  rw [← hs, Function.comp_apply, Equiv.symm_apply_apply, ← homogeneous_unitObj_iff (k := k)]
  exact ⟨homogeneous_of_retract f.hom f.inv f.hom_inv_id,
    homogeneous_of_retract f.inv f.hom f.inv_hom_id⟩

/-- The objects of the matrix model that are homogeneous of a degree, `FusionMat.homogeneous`, are
those of the official homogeneous component, `Published2.GradedFusion.component`, for each grading
of the model by the degrees of the labels. -/
theorem homogeneous_eq_component [Group G] [MonoidalCategory (Obj k S)] [IsFusion k (Obj k S)]
    (γ : FusionGrading k G (Obj k S)) (g : G) :
    homogeneous (k := k) (γ.deg ∘ labelEquiv) g = Published2.GradedFusion.component γ g := by
  have hs (X : Obj k S) [Simple X] :
      homogeneous (γ.deg ∘ labelEquiv) g X ↔ γ.deg (SimpleClass.mk X) = g := by
    rw [homogeneous_iff, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
  ext X
  constructor
  · intro hX
    obtain ⟨n, l, ι, π, h1, h2, h3⟩ := exists_decomposition X
    let b : Bicone fun i => unitObj (k := k) (l i) :=
      { pt := X
        π := π
        ι := ι
        ι_π := fun i j => by
          by_cases hij : i = j
          · subst hij
            rw [dif_pos rfl, eqToHom_refl]
            exact h1 i
          · rw [dif_neg hij]
            exact h2 i j hij }
    exact ⟨n, _, b, ⟨isBilimitOfTotal b h3⟩, ⟨Iso.refl _⟩, fun i => ⟨simple_unitObj _,
      (hs _).1 (homogeneous_of_retract _ _ (h1 i) hX)⟩⟩
  · rintro ⟨n, T, b, ⟨hb⟩, ⟨e⟩, hT⟩
    refine homogeneous_of_retract e.hom e.inv e.hom_inv_id
      (homogeneous_of_total b.π b.ι (IsBilimit.total hb) fun i => ?_)
    obtain ⟨_, h⟩ := hT i
    exact (hs _).2 h

/-- The grading of the matrix model by a degree function on the labels, `FusionMat.grading`, is the
official grading, `Published2.GradedFusion.grading`, by the degrees of the simple objects. -/
theorem exists_grading_eq [Fintype S] [DecidableEq S] [Group G] (N : S → S → S → Prop)
    [∀ s t u, Decidable (N s t u)] (F F' : S → S → S → S → S → S → k) (e : S)
    (h : Coherent N F F' e) (deg : S → G) (hN : ∀ s t u, N s t u → deg u = deg s * deg t) :
    letI := monoidalCategory N F F' e h
    ∀ [IsFusion k (Obj k S)], ∃ γ : FusionGrading k G (Obj k S), γ.deg = deg ∘ labelEquiv.symm ∧
      FusionMat.grading N F F' e h deg hN = Published2.GradedFusion.grading γ := by
  let := monoidalCategory N F F' e h
  intro _
  let γ : FusionGrading k G (Obj k S) :=
    { deg := deg ∘ labelEquiv.symm
      deg_eq_mul := fun X Y Z _ _ _ ⟨r⟩ => (homogeneous_iff deg _ Z).1 <|
        homogeneous_of_retract r.i r.r r.retract <| homogeneous_tensorObj N hN
          ((homogeneous_iff deg _ X).2 rfl) ((homogeneous_iff deg _ Y).2 rfl) }
  refine ⟨γ, rfl, ?_⟩
  have hc : (FusionMat.grading N F F' e h deg hN).component =
      (Published2.GradedFusion.grading γ).component :=
    funext fun g => by
      refine Eq.trans ?_ (homogeneous_eq_component γ g)
      rw [show γ.deg = deg ∘ labelEquiv.symm from rfl, Function.comp_assoc, Equiv.symm_comp_self,
        Function.comp_id]
      rfl
  generalize FusionMat.grading N F F' e h deg hN = a at hc
  generalize Published2.GradedFusion.grading γ = b at hc
  cases a
  cases b
  cases hc
  rfl

end Published2.Links.GradedFusion
