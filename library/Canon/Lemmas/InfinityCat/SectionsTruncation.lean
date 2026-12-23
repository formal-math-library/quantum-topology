import Canon.Lemmas.InfinityCat.CoreflectionCoCartesian
import Canon.Lemmas.InfinityCat.CoreflectionSectionsFinal
import Canon.Lemmas.InfinityCat.SectionColimitFull
import Canon.Lemmas.InfinityCat.StableSections.Values
import Canon.Lemmas.InfinityCat.TruncationTransport

/-!
# Truncation of coCartesian sections

Let `p` be a coCartesian fibration with t-structures on its fibres and `u : K ⟶ S` a diagram
along whose edges the transports are exact and respect both parts.  Every coCartesian section
over `u` receives an arrow whose value at each vertex is a truncation arrow: the pointwise
coreflections assemble, and the source is again coCartesian.

## Main results

* `InfinityCat.fullSectionsValue_comp_ι`: the value of a family of sections at a vertex.
* `InfinityCat.exists_truncation_section`: truncation of coCartesian sections.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X S K T : SSet.{u}} {p : X ⟶ S} {u : K ⟶ S} {C : Set (((ihom K).obj X) _⦋0⦌)}

/-- The value of a family of sections at a vertex is the family at that vertex. -/
theorem fullSectionsValue_comp_ι [Quasicategory S] (k : K _⦋0⦌)
    (g : T ⟶ (fullSections p u C : SSet.{u})) :
    (g ≫ fullSectionsValue p u C k) ≫ (fibre p (u.app _ k)).ι =
      lift (SSet.const k) (𝟙 T) ≫ MonoidalClosed.uncurry (g ≫ (fullSections p u C).ι) := by
  rw [fullSectionsValue, sectionValue]
  simp only [Category.assoc, Subcomplex.lift_ι]
  rw [MonoidalClosed.uncurry_natural_left, ← Subcomplex.homOfLE_ι (inf_le_left :
    fullSections p u C ≤ sections p u), MonoidalClosed.uncurry_natural_left]
  ext d t
  rfl

/-- **Truncation of coCartesian sections.** -/
theorem exists_truncation_section [Quasicategory X] [Quasicategory S]
    (hp : IsCoCartesianFibration p) {P Q : Set (X _⦋0⦌)}
    (ht : ∀ k, IsTStructure (fibre p (u.app _ k) : SSet.{u}) (fibreMembers p P (u.app _ k))
      (fibreMembers p Q (u.app _ k)))
    (hP : ∀ e : X _⦋1⦌, IsCoCartesianEdge p e → X.δ 1 e ∈ P → X.δ 0 e ∈ P)
    (hQ : ∀ (e : X _⦋1⦌) (a : K _⦋1⦌), IsCoCartesianEdge p e → p.app _ e = u.app _ a →
      X.δ 1 e ∈ Q → X.δ 0 e ∈ Q)
    (hF : ∀ {k l : K _⦋0⦌} (a : Edge k l), ∃ F, IsAssociatedFunctor p (a.map u) F ∧
      PreservesColimitsOfShape (Λ[2, 0] : SSet.{u}) F ∧ ∀ v,
      IsZeroVertex (fibre p (u.app _ k) : SSet.{u}) v →
        IsZeroVertex (fibre p (u.app _ l) : SSet.{u}) (F.app _ v))
    (hC : ∀ v ∈ (sections p u).obj (op ⦋0⦌), (v ∈ C ↔
      ∀ e, IsCoCartesianEdge p (((homVertexEquiv K X).symm v).app _ e)))
    (x : (fullSections p u C : SSet.{u}) _⦋0⦌) :
    ∃ ε : Δ[1] ⟶ (fullSections p u C : SSet.{u}),
      ε.app _ (stdSimplex.obj₀Equiv.symm 1) = x ∧
      ∀ k, IsTruncationArrow (fibreMembers p P (u.app _ k)) (fibreMembers p Q (u.app _ k))
        (ε ≫ fullSectionsValue p u C k) := by
  have := hp.1
  choose η hη hη₁ using fun k =>
    (ht k).exists_isTruncationArrow ((fullSectionsValue p u C k).app _ x)
  let x' : K ⟶ X := (homVertexEquiv K X).symm x.1
  have hxu : x' ≫ p = u :=
    sections_vertex_comp (p := p) (u := u) ⟨x.1, x.2.1⟩
  have hxC : ∀ a : K _⦋1⦌, IsCoCartesianEdge p (x'.app _ a) :=
    (hC x.1 x.2.1).1 ((vertex_mem_fullSubcomplex_iff _).1 x.2.2)
  obtain ⟨H, hH₁, hHp, -, hHk⟩ := hp.exists_fibrewise_coreflection hP x'
    (fun k => η k ≫ (fibre p (u.app _ k)).ι)
    (fun k => (hη k).isFibreCoreflection (ht k))
    (fun k => by
      have e : endSimplex (op ⦋0⦌) 1 = stdSimplex.obj₀Equiv.symm (1 : Fin 2) :=
        SSet.stdSimplex.ext _ _ fun _ => rfl
      rw [e, NatTrans.comp_app_apply, hη₁]
      exact fullSectionsValue_app_val k x)
  have hstart : ∀ a : K _⦋1⦌, IsCoCartesianEdge p ((ι₀ ≫ H).app _ a) := fun a => by
    let G : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X := SSet.yonedaEquiv.symm a ▷ Δ[1] ≫ H
    let a' : Edge ((SSet.yonedaEquiv.symm a).app _ (stdSimplex.obj₀Equiv.symm 0))
        ((SSet.yonedaEquiv.symm a).app _ (stdSimplex.obj₀Equiv.symm 1)) :=
      Edge.mk a (Edge.yonedaEquiv_symm_app_zero (Edge.mk' a)).symm
        (Edge.yonedaEquiv_symm_app_one (Edge.mk' a)).symm
    let v : Δ[1] ⟶ S := SSet.yonedaEquiv.symm (a'.map u).edge
    have hGp : G ≫ p = fst _ _ ≫ v := by
      rw [Category.assoc, hHp, hxu, whiskerRight_fst_assoc]
      exact congrArg (fst (Δ[1] : SSet.{u}) Δ[1] ≫ ·) (yonedaEquiv_symm_comp a u)
    have hside : ∀ i, squareSide G i =
        η ((SSet.yonedaEquiv.symm a).app _ (stdSimplex.obj₀Equiv.symm i)) ≫ (fibre p _).ι :=
      fun i => by
        rw [squareSide, lift_whiskerRight_assoc, const_comp]
        exact hHk _
    have htop : ∀ i : Fin 2, SSet.yonedaEquiv (squareTop G i) =
        ((lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm i))) ≫ H).app _ a := fun i => by
      rw [squareTop, SSet.yonedaEquiv_comp]
      refine congrArg (H.app _) (Prod.ext ?_ rfl)
      exact SSet.yonedaEquiv_symm_app_id a
    have hbot : IsCoCartesianEdge p (SSet.yonedaEquiv (squareTop G 1)) := by
      rw [htop]
      have e : (lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ H) = x' := hH₁
      rw [e]
      exact hxC a
    have h := hp.isCoCartesianEdge_coreflection hP G v hGp
      (fun i => by
        rw [hside]
        exact (hη _).isFibreCoreflection (ht _))
      hbot fun Φ hΦp hΦ₀ hΦ₁ hΦs => by
        obtain ⟨η'', hη'', he⟩ := hp.exists_isTruncationArrow_transport (a'.map u) (ht _) (ht _)
          (hF a') (fun e he _ => hP e he) (fun e he hef => hQ e a he hef) Φ hΦp hΦ₀ hΦ₁ (hη _)
          (hΦs.trans (hside 0))
        rw [he]
        exact hη''.isFibreCoreflection (ht _)
    rw [htop] at h
    exact h
  let H' : K ⊗ Δ[1] ⟶ X := H
  obtain ⟨g, hg⟩ := exists_hom_sections (π := p) (u := u) H' (by rw [hHp, hxu])
  have hle : Subcomplex.range (g ≫ (sections p u).ι) ≤ fullSections p u C := by
    refine le_inf ?_ (range_le_fullSubcomplex _ fun t => ?_)
    · rintro d _ ⟨t, rfl⟩
      exact (g.app d t).2
    · refine (hC _ (g.app _ t).2).2 fun a => ?_
      rw [show ((g.app (op ⦋0⦌) t)).1 = (g ≫ (sections p u).ι).app _ t from rfl,
        homVertexEquiv_symm_app_eq_lift_comp_uncurry, hg]
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
      obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
      · exact hstart a
      · exact (congrArg (fun φ : K ⟶ X => IsCoCartesianEdge p (φ.app _ a)) hH₁).mpr (hxC a)
  let ε : Δ[1] ⟶ (fullSections p u C : SSet.{u}) := Subcomplex.lift _ hle
  refine ⟨ε, ?_, fun k => ?_⟩
  · refine Subtype.ext ?_
    rw [show (ε.app _ (stdSimplex.obj₀Equiv.symm 1)).1 =
      (g ≫ (sections p u).ι).app _ (stdSimplex.obj₀Equiv.symm 1) from rfl,
      ← (homVertexEquiv K X).symm.injective.eq_iff,
      homVertexEquiv_symm_app_eq_lift_comp_uncurry, hg]
    exact hH₁
  · have e : ε ≫ fullSectionsValue p u C k = η k := by
      rw [← cancel_mono (fibre p (u.app _ k)).ι, fullSectionsValue_comp_ι, Subcomplex.lift_ι, hg]
      exact hHk k
    rw [e]
    exact hη k

end InfinityCat
