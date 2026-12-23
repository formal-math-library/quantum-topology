import Canon.Lemmas.GeometricCanonicalBasis.FlagCoarsening
import Canon.Lemmas.GeometricCanonicalBasis.SequencePoints
import Canon.FurtherNotions.GeometricCanonicalBasis.SequenceMaps

/-!
# The cartesian squares of Lusztig's induction

Let `E'` be the scheme of the exact sequences `0 → W → V → T → 0` of representations of a quiver,
with its morphisms to the representations `T`, to the representations `W` and to the scheme `E''` of
the representations `V` with a subrepresentation of the dimension of `W`. A stable flag of `T` and a
stable flag of `W` together are the same as a stable flag of `V` one of whose steps is `W`. So the
schemes of flags of `T` and of `W`, both pulled back to `E'`, have a fibre product over `E'` that is
also the pull-back of the scheme of the flags of `V` along `E' → E''`.

## Main results

* `isStableFlag_iff`: a flag of the middle term is stable if and only if the flags of the two ends
  are.
* `exists_isPullback_coarsening`: the cartesian square.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Limits

namespace ComparisonTheorems.GeometricCanonicalBasis

section Stable

variable {I Ω : Type u} {out inn : Ω → I} {k : Type u} [Field k] {S : Scheme.{u}} {m m' : ℕ}
  {ν : Fin m → I → ℕ} {ν' : Fin m' → I → ℕ} {κ : Fin (m + m') → I → ℕ} {d t w : I → ℕ}
  {A : ∀ i, Matrix (Fin (d i)) (Fin (w i)) Γ(S, ⊤)}
  {B : ∀ i, Matrix (Fin (t i)) (Fin (d i)) Γ(S, ⊤)}
  {V'' : ∀ i, BundleFlag (t i) (fun r => ν r i) S}
  {V' : ∀ i, BundleFlag (w i) (fun r => ν' r i) S}
  {V : ∀ i, BundleFlag (d i) (fun r => κ r i) S} {x : S ⟶ repSpace out inn k d}
  {y : S ⟶ repSpace out inn k t} {z : S ⟶ repSpace out inn k w}

/-- In an exact sequence of representations the flag of the middle term is stable if and only if the
flags of the two ends are. -/
theorem isStableFlag_iff (h : ∀ i, IsFlagExtension (A i) (B i) (V'' i) (V' i) (V i))
    (hAB : ∀ i, IsExactPair (A i) (B i)) (hd : ∀ i, d i = t i + w i)
    (hA : ∀ a, pointMatrix x a * A (out a) = A (inn a) * pointMatrix z a)
    (hB : ∀ a, B (inn a) * pointMatrix x a = pointMatrix y a * B (out a)) :
    IsStableFlag x V ↔ IsStableFlag y V'' ∧ IsStableFlag z V' := by
  have hA' (a : Ω) (s : S) (v) : germMap (pointMatrix x a) s (germMap (A (out a)) s v) =
      germMap (A (inn a)) s (germMap (pointMatrix z a) s v) := by
    rw [← germMap_mul, hA, germMap_mul]
  have hB' (a : Ω) (s : S) (v) : germMap (B (inn a)) s (germMap (pointMatrix x a) s v) =
      germMap (pointMatrix y a) s (germMap (B (out a)) s v) := by
    rw [← germMap_mul, hB, germMap_mul]
  refine ⟨fun hx => ⟨fun s r a v hv => ?_, fun s r a v hv => ?_⟩, fun ⟨hy, hz⟩ s r a v hv => ?_⟩
  · rw [← (h _).map_sub] at hv ⊢
    obtain ⟨v, hv, rfl⟩ := hv
    exact ⟨_, hx s _ a v hv, hB' a s v⟩
  · obtain ⟨L, C, hs⟩ := (hAB (inn a)).exists_isSplitting (by simpa using hd _) s
    have := hx s ⟨m + r.1, by omega⟩ a (germMap (A (out a)) s v) (by
      rw [(h _).sub_add s r]
      exact ⟨v, hv, rfl⟩)
    rw [(h _).sub_add s r] at this
    obtain ⟨v', hv', h'⟩ := this
    have e := hs.injective (h'.trans (hA' a s v))
    change germMap (pointMatrix z a) s v ∈ _
    rwa [← e]
  · obtain ⟨r, hr'⟩ := r
    obtain hr | hr := le_total r m
    · have e := (h (inn a)).sub_eq_comap (hAB _) (hd _) s ⟨r, by omega⟩
      have e' := (h (out a)).sub_eq_comap (hAB _) (hd _) s ⟨r, by omega⟩
      refine e.ge (Submodule.mem_comap.2 ?_)
      refine (congrArg (· ∈ _) (hB' a s v)).mpr ?_
      exact hy s _ a _ (e'.le hv)
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hr
      rw [(h _).sub_add s ⟨r, by omega⟩] at hv ⊢
      obtain ⟨v, hv, rfl⟩ := hv
      exact ⟨_, hz s _ a v hv, (hA' a s v).symm⟩

end Stable

variable {I Ω : Type u} [Finite I] {out inn : Ω → I} {k : Type u} [Field k] {m m' : ℕ}
  {t w : I → ℕ} {ν : Fin m → I → ℕ} {ν' : Fin m' → I → ℕ} {S T : Scheme.{u}}

/-- Every sequence of representations over `T` is the pullback of the universal one by one map. -/
theorem pullback_universalSequence_bijective (T : Scheme.{u}) :
    Function.Bijective fun f : T ⟶ sequenceScheme out inn k t w =>
      (universalSequence out inn k t w).pullback f := by
  let e := (repSequenceFunctor out inn k t w).representableBy
  have h (f : T ⟶ sequenceScheme out inn k t w) :
      e.homEquiv f = (universalSequence out inn k t w).pullback f := e.homEquiv_eq f
  refine ⟨fun f g hfg => e.homEquiv.injective ((h f).trans (hfg.trans (h g).symm)), fun q => ?_⟩
  obtain ⟨f, hf⟩ := e.homEquiv.surjective q
  exact ⟨f, (h f).symm.trans hf⟩

variable (out inn k t w) in
/-- The image map stands for the middle term of the universal sequence with its stable flag. -/
theorem homEquiv_imageMap :
    (flagFamilyRepresentableBy out inn k (t + w) ![t, w]).homEquiv (imageMap out inn k t w) =
      ⟨((universalSequence out inn k t w).mid, (universalSequence out inn k t w).stableFlag.part),
        (universalSequence out inn k t w).stableFlag.stable⟩ :=
  congrArg ((stableFlagFunctorIso out inn k (t + w) ![t, w]).hom.app (op _))
    ((flagSchemeRepresentableBy out inn k (t + w) ![t, w]).homEquiv.apply_symm_apply _)

variable (out inn k t w) in
/-- The image map followed by the map that forgets the flag gives the middle term. -/
theorem imageMap_comp_flagMap : imageMap out inn k t w ≫ flagMap out inn k (t + w) ![t, w] =
    (universalSequence out inn k t w).mid := by
  rw [comp_flagMap, homEquiv_imageMap]

/-- The flag of a point of the image map is the flag of the sequence at this point. -/
theorem flagPoint_comp_imageMap (f : T ⟶ sequenceScheme out inn k t w) (i : I) :
    flagPoint (f ≫ imageMap out inn k t w) i =
      ((universalSequence out inn k t w).pullback f).stableFlag.part i := by
  rw [flagPoint_comp, RepSequence.stableFlag_pullback, flagPoint, homEquiv_imageMap]
  rfl

/-- A commutative square is cartesian if it has the universal property on elements. -/
theorem isPullback_of_existsUnique {C : Type*} [Category C] {P X Y Z : C} {a : P ⟶ X} {b : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (w : a ≫ f = b ≫ g)
    (h : ∀ ⦃T : C⦄ (x : T ⟶ X) (y : T ⟶ Y), x ≫ f = y ≫ g → ∃! l : T ⟶ P, l ≫ a = x ∧ l ≫ b = y) :
    IsPullback a b f g := by
  choose l hl hl' using h
  exact ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk w (fun s => l s.fst s.snd s.condition)
    (fun s => (hl _ _ s.condition).1) (fun s => (hl _ _ s.condition).2)
    fun s r h h' => hl' _ _ s.condition r ⟨h, h'⟩⟩⟩

/-- The universal property of the fibre product of two pull-backs. -/
theorem existsUnique_of_isPullback {C : Type*} [Category C] {T X Y X' Y' S P A B : C}
    {f : X ⟶ A} {g : S ⟶ A} {f' : Y ⟶ B} {g' : S ⟶ B} {a : X' ⟶ X} {a' : X' ⟶ S} {b : Y' ⟶ Y}
    {b' : Y' ⟶ S} {p : P ⟶ X'} {p' : P ⟶ Y'} (h : IsPullback a a' f g) (h' : IsPullback b b' f' g')
    (hP : IsPullback p p' a' b') {x : T ⟶ X} {y : T ⟶ Y} {z : T ⟶ S} (hx : x ≫ f = z ≫ g)
    (hy : y ≫ f' = z ≫ g') :
    ∃! l : T ⟶ P, l ≫ p ≫ a = x ∧ l ≫ p' ≫ b = y ∧ l ≫ p ≫ a' = z := by
  have e : h.lift x z hx ≫ a' = h'.lift y z hy ≫ b' :=
    (h.lift_snd _ _ _).trans (h'.lift_snd _ _ _).symm
  refine ⟨hP.lift _ _ e, ⟨?_, ?_, ?_⟩, fun l ⟨h₁, h₂, h₃⟩ => ?_⟩
  · rw [← Category.assoc, hP.lift_fst, h.lift_fst]
  · rw [← Category.assoc, hP.lift_snd, h'.lift_fst]
  · rw [← Category.assoc, hP.lift_fst, h.lift_snd]
  · refine hP.hom_ext (h.hom_ext ?_ ?_) (h'.hom_ext ?_ ?_)
    · rw [hP.lift_fst, h.lift_fst, Category.assoc, h₁]
    · rw [hP.lift_fst, h.lift_snd, Category.assoc, h₃]
    · rw [hP.lift_snd, h'.lift_fst, Category.assoc, h₂]
    · rw [hP.lift_snd, h'.lift_snd, Category.assoc, ← hP.w, h₃]

/-- Let `P` be the fibre product of the scheme of the exact sequences with the schemes of the flags
of the quotient and of the flags of the subrepresentation. Then `P` is also the pull-back of the
scheme of those flags of the middle term that have the subrepresentation as a step. -/
theorem exists_isPullback_coarsening {P : Scheme.{u}} {α : P ⟶ flagScheme out inn k t ν}
    {β : P ⟶ flagScheme out inn k w ν'} {q : P ⟶ sequenceScheme out inn k t w}
    (hα : α ≫ flagMap out inn k t ν = q ≫ quotMap out inn k t w)
    (hβ : β ≫ flagMap out inn k w ν' = q ≫ subMap out inn k t w)
    (hP : ∀ ⦃T : Scheme.{u}⦄ (x : T ⟶ flagScheme out inn k t ν) (y : T ⟶ flagScheme out inn k w ν')
      (z : T ⟶ sequenceScheme out inn k t w),
      x ≫ flagMap out inn k t ν = z ≫ quotMap out inn k t w →
        y ≫ flagMap out inn k w ν' = z ≫ subMap out inn k t w →
          ∃! l : T ⟶ P, l ≫ α = x ∧ l ≫ β = y ∧ l ≫ q = z)
    {ρ : flagScheme out inn k (t + w) (Fin.append ν ν') ⟶ flagScheme out inn k (t + w) ![t, w]}
    (hρ : ρ ≫ flagMap out inn k (t + w) ![t, w] = flagMap out inn k (t + w) (Fin.append ν ν'))
    (hρ' : ∀ ⦃T : Scheme.{u}⦄ (f : T ⟶ flagScheme out inn k (t + w) (Fin.append ν ν')) (i : I)
      (s : T), (flagPoint (f ≫ ρ) i).sub s 1 = (flagPoint f i).sub s ⟨m, by omega⟩) :
    ∃ e : P ⟶ flagScheme out inn k (t + w) (Fin.append ν ν'),
      (∀ i, IsFlagExtension (((universalSequence out inn k t w).pullback q).inc i)
        (((universalSequence out inn k t w).pullback q).proj i) (flagPoint α i) (flagPoint β i)
        (flagPoint e i)) ∧ IsPullback e q ρ (imageMap out inn k t w) := by
  let u := universalSequence out inn k t w
  have hV (i : I) := ((u.pullback q).isExactPair i).exists_isFlagExtension rfl (append_apply i)
    (flagPoint α i) (flagPoint β i)
  choose V hV using hV
  have hα' : α ≫ flagMap out inn k t ν = (u.pullback q).quot := hα
  have hβ' : β ≫ flagMap out inn k w ν' = (u.pullback q).sub := hβ
  have hs : IsStableFlag (u.pullback q).mid V :=
    (isStableFlag_iff hV (u.pullback q).isExactPair (fun _ => rfl) (u.pullback q).mid_mul_inc
      (u.pullback q).proj_mul_mid).2
      ⟨hα' ▸ isStableFlag_flagPoint α, hβ' ▸ isStableFlag_flagPoint β⟩
  obtain ⟨e, he, rfl⟩ := hs.exists_flagPoint_eq
  refine ⟨e, hV, isPullback_of_existsUnique ?_ fun T f g hfg => ?_⟩
  · refine hom_flagScheme_ext ?_ fun i => BundleFlag.ext_two_step fun s => ?_
    · rw [Category.assoc, hρ, he, Category.assoc, imageMap_comp_flagMap]
      rfl
    · rw [hρ', flagPoint_comp_imageMap, (hV i).sub_eq_range]
      rfl
  · let r := u.pullback g
    have hf (i : I) (s : T) : (flagPoint f i).sub s ⟨m, by omega⟩ =
        LinearMap.range (germMap (r.inc i) s) := by
      rw [← hρ', hfg, flagPoint_comp_imageMap]
      rfl
    have hfm : f ≫ flagMap out inn k (t + w) (Fin.append ν ν') = r.mid := by
      rw [← hρ, ← Category.assoc, hfg, Category.assoc, imageMap_comp_flagMap]
      rfl
    have hU (i : I) := (r.isExactPair i).exists_isFlagExtension_of_sub_eq rfl (append_apply i)
      (flagPoint f i) (hf i)
    choose U'' U' hU using hU
    obtain ⟨h₁, h₂⟩ := (isStableFlag_iff hU r.isExactPair (fun _ => rfl) r.mid_mul_inc
      r.proj_mul_mid).1 (hfm ▸ isStableFlag_flagPoint f)
    obtain ⟨x, hx, rfl⟩ := h₁.exists_flagPoint_eq
    obtain ⟨y, hy, rfl⟩ := h₂.exists_flagPoint_eq
    have hr {l : T ⟶ P} (hl : l ≫ q = g) : (u.pullback q).pullback l = r := by
      rw [← RepSequence.pullback_comp, hl]
    have key {l : T ⟶ P} (hl : l ≫ q = g) (i : I) : IsFlagExtension (r.inc i) (r.proj i)
        (flagPoint (l ≫ α) i) (flagPoint (l ≫ β) i) (flagPoint (l ≫ e) i) := by
      rw [flagPoint_comp l, flagPoint_comp l, flagPoint_comp l, ← hr hl]
      exact (hV i).pullback l
    obtain ⟨l, ⟨hlα, hlβ, hl⟩, hl'⟩ := hP x y g hx hy
    refine ⟨l, ⟨hom_flagScheme_ext ?_ fun i => ?_, hl⟩, fun l' ⟨h, h'⟩ => hl' l' ?_⟩
    · rw [Category.assoc, he, hfm, ← hr hl]
      rfl
    · have := key hl i
      rw [hlα, hlβ] at this
      exact this.eq (hU i) (r.isExactPair i) rfl
    · have h₁ (i : I) := (h ▸ key h' i).eq_ends (hU i) (r.isExactPair i) rfl
      refine ⟨hom_flagScheme_ext ?_ fun i => (h₁ i).1, hom_flagScheme_ext ?_ fun i => (h₁ i).2, h'⟩
      · rw [Category.assoc, hα', hx, ← hr h']
        rfl
      · rw [Category.assoc, hβ', hy, ← hr h']
        rfl

end ComparisonTheorems.GeometricCanonicalBasis
