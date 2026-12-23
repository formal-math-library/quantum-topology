import Canon.HigherCat.SymmetricMonoidalSegal
import Canon.Lemmas.FurtherTheory.FusionLoops.Families.Composition
import Canon.Lemmas.HigherCat.TerminalLevels

/-!
# Homotopy categories of Γ-objects whose Segal maps are Dwyer–Kan equivalences

For a symmetric monoidal n-fold Segal space whose values need not be complete the Segal maps are
Dwyer–Kan equivalences, not levelwise weak equivalences. The homotopy category does not see the
difference: the homotopy category of a power of a Segal space is the category of tuples of objects
of its homotopy category, and a Dwyer–Kan equivalence of Segal spaces is an equivalence of homotopy
categories. So the Segal functors of the homotopy categories are still equivalences.

## Main results

* `HigherCat.isEquivalence_pi'_hoCat_map_π`: the homotopy category of a power.
* `HigherCat.IsSymmetricMonoidalSegal.isEquivalence_pi'_hoCat_map`: the Segal functors.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

namespace HigherCat

open NUpleSimplicialSpace
open FurtherTheory.FusionLoops.FusionFieldTheory.Core (isEquivalence_hoCatPair hoCatPair)
open FurtherTheory.FusionLoops.HigherCat (IsNFoldSegal.isSegalSpace_zeroSlice)
open FurtherTheory.FusionLoops.HigherCat.HoCatSanity (hoCat.map_isEquivalence_of_isNFoldSegal)

/-- If the objects of `D` are the `m`-tuples of objects of `C`, then the pairs of an object of `C`
and one of `D` are the `(m + 1)`-tuples. -/
theorem isEquivalence_pi'_finCases {C D : Type*} [Category* C] [Category* D] {m : ℕ}
    (F : Fin m → D ⥤ C) [hF : (Functor.pi' F).IsEquivalence] :
    (Functor.pi' fun i : Fin (m + 1) => (Fin.cases (CategoryTheory.Prod.fst C D)
      (fun j => CategoryTheory.Prod.snd C D ⋙ F j) i : C × D ⥤ C)).IsEquivalence := by
  refine { faithful := ⟨fun {p q} f g h => ?_⟩, full := ⟨fun {p q} φ => ?_⟩,
           essSurj := ⟨fun v => ?_⟩ }
  · exact Prod.ext (congrFun h 0)
      ((Functor.pi' F).map_injective (funext fun j => congrFun h j.succ))
  · refine ⟨(φ 0, (Functor.pi' F).preimage fun j => φ j.succ), funext fun i => ?_⟩
    refine Fin.cases rfl (fun j => ?_) i
    exact congrFun ((Functor.pi' F).map_preimage (X := p.2) (Y := q.2) fun j => φ j.succ) j
  · obtain ⟨d, ⟨e⟩⟩ := hF.essSurj.mem_essImage fun j => v j.succ
    exact ⟨(v 0, d), ⟨Pi.isoMk fun i => Fin.cases (Iso.refl _) (fun j => Pi.isoApp e j) i⟩⟩

variable {n : ℕ}

/-- A power with one more factor, with the first factor split off. -/
noncomputable def piFinSucc (X : NUpleSimplicialSpace.{u} n) (m : ℕ) :
    (∏ᶜ fun _ : Fin (m + 1) => X) ≅ X ⊗ ∏ᶜ fun _ : Fin m => X where
  hom := lift (Pi.π _ 0) (Pi.lift fun i => Pi.π (fun _ : Fin (m + 1) => X) i.succ)
  inv := Pi.lift (Fin.cases (fst _ _) fun i => snd _ _ ≫ Pi.π (fun _ : Fin m => X) i)
  hom_inv_id := by
    refine Pi.hom_ext _ _ fun i => ?_
    induction i using Fin.cases <;> simp
  inv_hom_id := by
    ext : 1
    · simp
    · refine Pi.hom_ext _ _ fun i => ?_
      simp

/-- The powers of an (n+1)-fold Segal space are (n+1)-fold Segal spaces, and their homotopy
categories are the categories of tuples of objects of its homotopy category. -/
theorem isEquivalence_pi'_hoCat_map_π {X : NUpleSimplicialSpace.{u} (n + 1)}
    (hX : IsNFoldSegal X) :
    ∀ m : ℕ, IsNFoldSegal (∏ᶜ fun _ : Fin m => X) ∧
      (Functor.pi' fun β : Fin m => hoCat.map (Pi.π (fun _ : Fin m => X) β)).IsEquivalence
  | 0 => by
    have hT : ∀ k, Nonempty (IsTerminal ((∏ᶜ fun _ : Fin 0 => X).obj k)) := fun k =>
      ⟨(IsTerminal.ofUniqueHom (fun _ => Pi.lift fun i : Fin 0 => i.elim0) fun _ _ =>
        Pi.hom_ext _ _ fun i => i.elim0).isTerminalObj ((evaluation _ _).obj k) _⟩
    have hP := isNFoldSegal_of_forall_isTerminal _ hT
    have hs : ∀ p q : hoCat (∏ᶜ fun _ : Fin 0 => X), Subsingleton (p ⟶ q) := fun p q => by
      obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 p
      obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 q
      have := subsingleton_vertices_of_isTerminal (nonempty_isTerminal_homSpace_obj _ hT x y
        (op (zeroIndex n))).some
      refine ⟨fun f g => ?_⟩
      obtain ⟨a, rfl⟩ := hoCat.exists_homMk_eq (IsNFoldSegal.isSegalSpace_zeroSlice hP) f
      obtain ⟨b, rfl⟩ := hoCat.exists_homMk_eq (IsNFoldSegal.isSegalSpace_zeroSlice hP) g
      exact congrArg hoCat.homMk (this.elim a b)
    refine ⟨hP, { faithful := ⟨fun _ => (hs _ _).elim _ _⟩, full := ⟨fun {p q} φ => ?_⟩,
                  essSurj := ⟨fun v => ?_⟩ }⟩
    · obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 p
      obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 q
      obtain rfl : x = y := (subsingleton_vertices_of_isTerminal (hT _).some).elim x y
      exact ⟨𝟙 _, funext fun i => i.elim0⟩
    · obtain ⟨x⟩ := nonempty_obj_of_isTerminal _ hT
      exact ⟨hoCat.mk x, ⟨Pi.isoMk fun i => i.elim0⟩⟩
  | m + 1 => by
    obtain ⟨hP, hE⟩ := isEquivalence_pi'_hoCat_map_π hX m
    refine ⟨(isNFoldSegal_tensor hX hP).of_iso (piFinSucc X m).symm, ?_⟩
    have := isEquivalence_hoCatPair hX hP
    have := isEquivalence_pi'_finCases fun β : Fin m => hoCat.map (Pi.π (fun _ : Fin m => X) β)
    let e := piFinSucc X m
    have : (hoCat.map e.hom).IsEquivalence :=
      (CategoryTheory.Equivalence.mk (hoCat.map e.hom) (hoCat.map e.inv)
        (eqToIso (by rw [← hoCat.map_comp, e.hom_inv_id, hoCat.map_id]))
        (eqToIso (by rw [← hoCat.map_comp, e.inv_hom_id, hoCat.map_id]))).isEquivalence_functor
    refine Functor.isEquivalence_of_iso (F := hoCat.map e.hom ⋙ hoCatPair _ _ ⋙
      Functor.pi' fun i : Fin (m + 1) => Fin.cases (CategoryTheory.Prod.fst _ _)
        (fun j => CategoryTheory.Prod.snd _ _ ⋙ hoCat.map (Pi.π (fun _ : Fin m => X) j)) i)
      (NatIso.pi' fun i => eqToIso ?_)
    have h₀ : hoCat.map e.hom ⋙ hoCat.map (fst _ _) = hoCat.map (Pi.π _ 0) :=
      (hoCat.map_comp _ _).symm.trans (congrArg hoCat.map (lift_fst _ _))
    have h₁ : hoCat.map e.hom ⋙ hoCat.map (snd _ _) = hoCat.map (Pi.lift fun i : Fin m =>
        Pi.π (fun _ : Fin (m + 1) => X) i.succ) :=
      (hoCat.map_comp _ _).symm.trans (congrArg hoCat.map (lift_snd _ _))
    refine Fin.cases h₀ (fun j => ?_) i
    refine (congrArg (· ⋙ hoCat.map (Pi.π (fun _ : Fin m => X) j)) h₁).trans ?_
    rw [← hoCat.map_comp, Pi.lift_π]
    rfl

/-- If the Segal maps of a functor `A` from `Γ` to (n+1)-fold Segal spaces are Dwyer–Kan
equivalences, then the functors from the homotopy category of `A⟨m⟩` to the `m`-tuples of objects
of that of `A⟨1⟩`, given by the Segal morphisms, are equivalences. -/
theorem IsSymmetricMonoidalSegal.isEquivalence_pi'_hoCat_map
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} (hA : IsSymmetricMonoidalSegal A) (m : ℕ) :
    (Functor.pi' fun β : Fin m =>
      hoCat.map (A.map (SegalGamma.segalMorphism m β))).IsEquivalence := by
  obtain ⟨hP, hE⟩ := isEquivalence_pi'_hoCat_map_π (hA.1 (1 : ℕ)) m
  have := hoCat.map_isEquivalence_of_isNFoldSegal (hA.1 (m : ℕ)) hP _ (hA.2 m)
  refine Functor.isEquivalence_of_iso (F := hoCat.map (Pi.lift fun β : Fin m =>
    A.map (SegalGamma.segalMorphism m β)) ⋙ Functor.pi' fun β : Fin m => hoCat.map (Pi.π _ β))
    (NatIso.pi' fun β => eqToIso ?_)
  show hoCat.map _ ⋙ hoCat.map _ = hoCat.map _
  rw [← hoCat.map_comp, Pi.lift_π]

end HigherCat
