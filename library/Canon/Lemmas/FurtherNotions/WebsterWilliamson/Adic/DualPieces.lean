import Canon.Lemmas.StatementNotions.WebsterWilliamson.CohomologyPieces
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.OneDegree
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.IteratedExtension

/-!
# Homological functors on complexes

The value of a homological functor at a bounded complex is its value at the cohomology in one
degree, if it vanishes at the cohomology in the other degrees.
-/

open CategoryTheory DerivedCategory Limits Pretriangulated Triangulated WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]

/-- A complex with cohomology in one degree. -/
theorem nonempty_iso_shift_single (K : Plus A) (d : ℤ) [K.IsGE d] [K.IsLE d] :
    Nonempty (K ≅ ((Plus.singleFunctor A 0).obj ((Plus.homologyFunctor A d).obj K))⟦-d⟧) := by
  obtain ⟨W, ⟨i⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE (Plus.ι.obj K) d
  let s : W ≅ (Plus.homologyFunctor A d).obj K :=
    ((singleFunctorCompHomologyFunctorIso _ d).app W).symm ≪≫ ((homologyFunctor _ d).mapIso i).symm
  exact ⟨Plus.ι.preimageIso (Y := (Plus.singleFunctor _ d).obj W) i ≪≫
    (Plus.singleFunctor _ d).mapIso s ≪≫
      ((Plus.singleFunctors _).shiftIso (-d) d 0 (by lia)).symm.app _⟩

/-- A property of complexes that is closed under extensions holds for a bounded complex, if it holds
for its cohomology. -/
theorem prop_of_single {Q : ObjectProperty (Plus A)} [Q.IsClosedUnderIsomorphisms]
    [Q.IsTriangulatedClosed₂] {K : Plus A} {b : ℤ} (hb : K.IsLE b)
    (h₀ : ∀ X : Plus A, IsZero X → Q X)
    (hK : ∀ j, Q (((Plus.singleFunctor A 0).obj ((Plus.homologyFunctor A j).obj K))⟦-j⟧)) :
    Q K := by
  let t : TStructure (Plus A) := Plus.TStructure.t
  obtain ⟨m, hm⟩ : ∃ m : ℕ, K.IsGE (b + 1 - m) := by
    obtain ⟨a, ha⟩ := K.property
    have : t.IsGE K a := (K.isGE_ι_obj_iff a).1 ha
    exact ⟨(b + 1 - a).toNat, t.isGE_of_ge K _ a (by lia)⟩
  induction m generalizing K with
  | zero =>
    have h₁ : t.IsGE K (b + 1) := by simpa using hm
    have h₂ : t.IsLE K b := hb
    exact h₀ K (t.isZero K b (b + 1))
  | succ m ih =>
    let d : ℤ := b + 1 - ((m + 1 : ℕ) : ℤ)
    obtain ⟨⟨e⟩, e'⟩ := nonempty_homology_trunc_iso K d
    have : K.IsGE d := hm
    have : t.IsLE K b := hb
    have : Plus.IsLE ((t.truncLE d).obj K) d := inferInstanceAs (t.IsLE _ _)
    have : Plus.IsGE ((t.truncLE d).obj K) d := inferInstanceAs (t.IsGE _ _)
    have : Plus.IsGE ((t.truncGT d).obj K) (d + 1) := inferInstanceAs (t.IsGE _ _)
    refine Q.ext_of_isTriangulatedClosed₂ _ (t.triangleLEGT_distinguished d K) ?_
      (ih (inferInstanceAs (t.IsLE ((t.truncGT d).obj K) b)) (fun j ↦ ?_) ?_)
    · obtain ⟨i⟩ := nonempty_iso_shift_single ((t.truncLE d).obj K) d
      exact Q.prop_of_iso (i ≪≫ (shiftFunctor _ (-d)).mapIso
        ((Plus.singleFunctor A 0).mapIso e)).symm (hK d)
    · obtain hj | hj := lt_or_ge d j
      · exact Q.prop_of_iso ((shiftFunctor _ (-j)).mapIso
          ((Plus.singleFunctor A 0).mapIso (e' j hj).some)) (hK j)
      · exact h₀ _ ((shiftFunctor _ (-j)).map_isZero ((Plus.singleFunctor A 0).map_isZero
          (Plus.isZero_homology_of_isGE ((t.truncGT d).obj K) (d + 1) j (by lia))))
    · have : b + 1 - (m : ℤ) = d + 1 := by lia
      rwa [this]

section

variable {B : Type*} [Category* B] [Abelian B] (H : Plus A ⥤ B) [H.IsHomological]

instance : (ObjectProperty.IsClosedUnderIsomorphisms fun K : Plus A ↦ IsZero (H.obj K)) where
  of_iso e h := h.of_iso (H.mapIso e.symm)

/-- The objects where a homological functor vanishes are closed under extensions. -/
instance : (ObjectProperty.IsTriangulatedClosed₂ fun K : Plus A ↦ IsZero (H.obj K)) :=
  .mk' fun T hT h₁ h₃ ↦ (H.map_distinguished_exact T hT).isZero_of_both_zeros
    (h₁.eq_of_src _ _) (h₃.eq_of_tgt _ _)

/-- A map is an isomorphism on a homological functor, if the functor vanishes at the cone and at the
fibre. -/
theorem isIso_map_of_isZero {T : Triangle (Plus A)} (hT : T ∈ distTriang _)
    (h₁ : IsZero (H.obj (T.obj₃⟦(-1 : ℤ)⟧))) (h₃ : IsZero (H.obj T.obj₃)) :
    IsIso (H.map T.mor₁) := by
  have : Mono (H.map T.mor₁) :=
    (H.map_distinguished_exact _ (inv_rot_of_distTriang _ hT)).mono_g (h₁.eq_of_src _ _)
  have : Epi (H.map T.mor₁) := (H.map_distinguished_exact _ hT).epi_f (h₃.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

variable {K : Plus A} {e : ℤ} (hK : ∀ j, ∀ a ≠ e, IsZero (H.obj (((Plus.singleFunctor A 0).obj
  ((Plus.homologyFunctor A j).obj K))⟦-a⟧)))

include hK

/-- A homological functor vanishes at the complexes with the cohomology of `K` in other degrees. -/
theorem isZero_obj_of_homology {M : Plus A} {b : ℤ} (hb : M.IsLE b)
    (hM : ∀ i, IsZero ((Plus.homologyFunctor A i).obj M) ∨ i ≠ e ∧ ∃ j,
      Nonempty ((Plus.homologyFunctor A i).obj M ≅ (Plus.homologyFunctor A j).obj K)) :
    IsZero (H.obj M) := by
  refine prop_of_single (Q := fun K ↦ IsZero (H.obj K)) hb (fun _ ↦ H.map_isZero) fun i ↦ ?_
  obtain h | ⟨hi, j, ⟨i'⟩⟩ := hM i
  · exact H.map_isZero ((shiftFunctor _ (-i)).map_isZero ((Plus.singleFunctor A 0).map_isZero h))
  · exact (hK j i hi).of_iso (H.mapIso ((shiftFunctor _ (-i)).mapIso
      ((Plus.singleFunctor A 0).mapIso i')))

/-- The value of a homological functor at a bounded complex is that at its cohomology in degree `e`,
if it vanishes at the cohomology sheaves in the other degrees. -/
theorem nonempty_obj_iso_single {b : ℤ} (hb : K.IsLE b) :
    Nonempty (H.obj K ≅ H.obj (((Plus.singleFunctor A 0).obj
      ((Plus.homologyFunctor A e).obj K))⟦-e⟧)) := by
  let t : TStructure (Plus A) := Plus.TStructure.t
  have : t.IsLE K b := hb
  let d := e - 1
  let L := (t.truncGT d).obj K
  obtain ⟨-, i₁⟩ := nonempty_homology_trunc_iso K d
  obtain ⟨⟨i₂⟩, i₃⟩ := nonempty_homology_trunc_iso L e
  have hL : t.IsLE L b := inferInstanceAs (t.IsLE ((t.truncGT d).obj K) b)
  have hL' (i : ℤ) (hi : i ≤ d) : IsZero ((Plus.homologyFunctor A i).obj L) := by
    have : Plus.IsGE L (d + 1) := inferInstanceAs (t.IsGE ((t.truncGT d).obj K) _)
    exact Plus.isZero_homology_of_isGE L (d + 1) i (by lia)
  -- the part in the degrees below `e`
  have h₁ : IsIso (H.map ((t.truncGTπ d).app K)) := by
    have hM (i : ℤ) : IsZero ((Plus.homologyFunctor A i).obj ((t.truncLE d).obj K)) ∨
        i ≤ d ∧ Nonempty ((Plus.homologyFunctor A i).obj ((t.truncLE d).obj K) ≅
          (Plus.homologyFunctor A i).obj K) := by
      obtain hi | hi := lt_or_ge d i
      · have : Plus.IsLE ((t.truncLE d).obj K) d := inferInstanceAs (t.IsLE _ _)
        exact .inl (Plus.isZero_homology_of_isLE _ d i hi)
      · exact .inr ⟨hi, nonempty_homology_truncLE_iso K hi⟩
    have hb' : Plus.IsLE ((t.truncLE d).obj K) d := inferInstanceAs (t.IsLE _ _)
    have h₀ : IsZero (H.obj ((t.truncLE d).obj K)) := isZero_obj_of_homology H hK hb' fun i ↦
      (hM i).imp_right fun h ↦ ⟨by lia, i, h.2⟩
    have h₁ : IsZero (H.obj (((t.truncLE d).obj K)⟦(1 : ℤ)⟧)) := by
      refine isZero_obj_of_homology H hK (b := d - 1) (t.isLE_shift _ d 1 (d - 1)) fun i ↦ ?_
      have e' := (homologyShiftIso (A := A) 1 i).app ((t.truncLE d).obj K)
      obtain h | ⟨h, ⟨e''⟩⟩ := hM (1 + i)
      · exact .inl (h.of_iso e')
      · exact .inr ⟨by lia, 1 + i, ⟨e' ≪≫ e''⟩⟩
    exact isIso_map_of_isZero H (T := ((t.triangleLEGT d).obj K).rotate)
      (rot_of_distTriang _ (t.triangleLEGT_distinguished d K))
      (h₀.of_iso (H.mapIso ((shiftFunctorCompIsoId _ (1 : ℤ) (-1) (by lia)).app _))) h₁
  -- the part in the degrees above `e`
  have h₂ : IsIso (H.map ((t.truncLEι e).app L)) := by
    have hM (i : ℤ) : IsZero ((Plus.homologyFunctor A i).obj ((t.truncGT e).obj L)) ∨
        e < i ∧ Nonempty ((Plus.homologyFunctor A i).obj ((t.truncGT e).obj L) ≅
          (Plus.homologyFunctor A i).obj K) := by
      obtain hi | hi := lt_or_ge e i
      · exact .inr ⟨hi, ⟨(i₃ i hi).some.symm ≪≫ (i₁ i (by lia)).some.symm⟩⟩
      · have : Plus.IsGE ((t.truncGT e).obj L) (e + 1) := inferInstanceAs (t.IsGE _ _)
        exact .inl (Plus.isZero_homology_of_isGE _ (e + 1) i (by lia))
    have hb' : Plus.IsLE ((t.truncGT e).obj L) b := inferInstanceAs (t.IsLE ((t.truncGT e).obj L) b)
    have h₀ : IsZero (H.obj ((t.truncGT e).obj L)) := isZero_obj_of_homology H hK hb' fun i ↦
      (hM i).imp_right fun h ↦ ⟨by lia, i, h.2⟩
    have h₁ : IsZero (H.obj (((t.truncGT e).obj L)⟦(-1 : ℤ)⟧)) := by
      refine isZero_obj_of_homology H hK (b := b + 1) (t.isLE_shift _ b (-1) (b + 1)) fun i ↦ ?_
      have e' := (homologyShiftIso (A := A) (-1) i).app ((t.truncGT e).obj L)
      obtain h | ⟨h, ⟨e''⟩⟩ := hM (-1 + i)
      · exact .inl (h.of_iso e')
      · exact .inr ⟨by lia, -1 + i, ⟨e' ≪≫ e''⟩⟩
    exact isIso_map_of_isZero H (T := (t.triangleLEGT e).obj L) (t.triangleLEGT_distinguished e L)
      h₁ h₀
  have : Plus.IsGE L e := t.isGE_truncGT_obj K d e
  have : Plus.IsGE ((t.truncLE e).obj L) e := inferInstanceAs (t.IsGE _ _)
  have : Plus.IsLE ((t.truncLE e).obj L) e := inferInstanceAs (t.IsLE _ _)
  obtain ⟨i⟩ := nonempty_iso_shift_single ((t.truncLE e).obj L) e
  exact ⟨asIso (H.map ((t.truncGTπ d).app K)) ≪≫ (asIso (H.map ((t.truncLEι e).app L))).symm ≪≫
    H.mapIso (i ≪≫ (shiftFunctor _ (-e)).mapIso ((Plus.singleFunctor A 0).mapIso
      (i₂ ≪≫ (i₁ e (by lia)).some.symm)))⟩

end

end FurtherNotions.WebsterWilliamson
