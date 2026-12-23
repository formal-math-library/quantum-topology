import Canon.Lemmas.GarsideBaxter.Polyhedron.Flag
import Canon.Lemmas.GarsideBaxter.Polyhedron.Injective

/-!
# A complex covered by the flag complexes of parabolic cosets

Let sets of simple elements `I T`, indexed by a family of types `T` that is closed under
intersection, lie in subgroups `H T` and satisfy `I (T ∩ T') = I T ∩ I T'`.  Their flag complexes
cover a complex whose pieces are indexed by a type and a coset of its subgroup: every face has a
least type, and each piece is the translate of the flag complex of its type.

* `GarsideBaxter.Polyhedron.typedFlag`: the union of the flag complexes.
* `GarsideBaxter.Polyhedron.cosetPiece`: the part of one type over one coset.
* `GarsideBaxter.Polyhedron.exists_least_type`: the least type of a face.
* `GarsideBaxter.Polyhedron.isFinitelyNull_cosetPiece`: a piece is finitely null when the flag
  complex of its type is.
-/

open Set

namespace GarsideBaxter.Polyhedron

variable {B G : Type*} [Group G]

/-- The union of the flag complexes of the types in a family. -/
def typedFlag (𝒯 : Set (Set B)) (I : Set B → Set G) : PreAbstractSimplicialComplex G where
  faces := {σ | ∃ T ∈ 𝒯, σ ∈ (flag (I T)).faces}
  isRelLowerSet_faces := fun _ ⟨T, hT, h⟩ =>
    ⟨h.1, fun _ hsub hne => ⟨T, hT, ((flag (I T)).isRelLowerSet_faces h).2 hsub hne⟩⟩

/-- The faces of the flag complex of `I` whose vertices lie in the coset `c`. -/
def cosetPiece (I : Set G) {H : Subgroup G} (c : G ⧸ H) : PreAbstractSimplicialComplex G where
  faces := {σ | σ ∈ (flag I).faces ∧ ∀ v ∈ σ, (v : G ⧸ H) = c}
  isRelLowerSet_faces := fun _ ⟨h, hc⟩ =>
    ⟨h.1, fun _ hsub hne => ⟨((flag I).isRelLowerSet_faces h).2 hsub hne,
      fun v hv => hc v (hsub hv)⟩⟩

/-- A piece lies in the union. -/
theorem cosetPiece_le_typedFlag {𝒯 : Set (Set B)} {I : Set B → Set G} {T : Set B} (hT : T ∈ 𝒯)
    {H : Subgroup G} (c : G ⧸ H) : cosetPiece (I T) c ≤ typedFlag 𝒯 I :=
  fun _ h => ⟨T, hT, h.1⟩

/-- Pieces grow with the simple elements and the cosets. -/
theorem cosetPiece_mono {I J : Set G} (hIJ : I ⊆ J) {H K : Subgroup G} {c : G ⧸ H} {d : G ⧸ K}
    (hcd : ∀ g : G, (g : G ⧸ H) = c → (g : G ⧸ K) = d) : cosetPiece I c ≤ cosetPiece J d :=
  fun _ ⟨h, hc⟩ => ⟨flag_mono hIJ h, fun v hv => hcd v (hc v hv)⟩

/-- A face whose vertices differ by elements of a subgroup lies over one coset. -/
theorem mk_eq_mk_of_mem_flag {I : Set G} {H : Subgroup G} (hIH : I ⊆ H) {σ : Finset G}
    (hσ : σ ∈ (flag I).faces) {a b : G} (ha : a ∈ σ) (hb : b ∈ σ) :
    (a : G ⧸ H) = (b : G ⧸ H) := by
  rcases hσ.2 a ha b hb with h | h
  · exact QuotientGroup.eq.2 (hIH h)
  · exact (QuotientGroup.eq.2 (hIH h)).symm

/-- **The least piece of a face.**  There is a type and a coset whose piece contains the face and
lies below every other piece containing it. -/
theorem exists_least_type [Finite B] {𝒯 : Set (Set B)} {I : Set B → Set G}
    {H : Set B → Subgroup G} {deg : G →* Multiplicative ℤ}
    (hinter : ∀ T ∈ 𝒯, ∀ T' ∈ 𝒯, T ∩ T' ∈ 𝒯 ∧ I (T ∩ T') = I T ∩ I T')
    (hIH : ∀ T ∈ 𝒯, I T ⊆ H T) (hH : Monotone H)
    (hdeg : ∀ T ∈ 𝒯, ∀ x ∈ I T, x ≠ 1 → 0 < (deg x).toAdd) {σ : Finset G}
    (hσ : σ ∈ (typedFlag 𝒯 I).faces) :
    ∃ T ∈ 𝒯, ∃ c : G ⧸ H T, σ ∈ (cosetPiece (I T) c).faces ∧
      ∀ T' ∈ 𝒯, ∀ c' : G ⧸ H T', σ ∈ (cosetPiece (I T') c').faces →
        T ⊆ T' ∧ ∀ g : G, (g : G ⧸ H T) = c → (g : G ⧸ H T') = c' := by
  obtain ⟨T₁, hT₁, hσ₁⟩ := hσ
  obtain ⟨T, ⟨hT, hσT⟩, hmin⟩ := Set.exists_min_image {T ∈ 𝒯 | σ ∈ (flag (I T)).faces} Set.ncard
    (toFinite _) ⟨T₁, hT₁, hσ₁⟩
  obtain ⟨g, hg⟩ := hσT.1
  have hcoset : ∀ v ∈ σ, (v : G ⧸ H T) = g := fun v hv =>
    mk_eq_mk_of_mem_flag (hIH T hT) hσT hv hg
  refine ⟨T, hT, g, ⟨hσT, hcoset⟩, fun T' hT' c' ⟨hσ', hc'⟩ => ?_⟩
  have hsame : ∀ a ∈ σ, ∀ b ∈ σ, a⁻¹ * b ∈ I T → b⁻¹ * a ∈ I T' → a = b := fun a _ b _ h h' => by
    by_contra hne
    have h1 := hdeg T hT _ h (mt inv_mul_eq_one.1 hne)
    have h2 := hdeg T' hT' _ h' (mt inv_mul_eq_one.1 (Ne.symm hne))
    rw [toAdd_deg_inv_mul] at h1 h2
    omega
  obtain ⟨hTT', hI⟩ := hinter T hT T' hT'
  have hσI : σ ∈ (flag (I (T ∩ T'))).faces := ⟨hσT.1, fun a ha b hb => by
    rw [hI]
    rcases hσT.2 a ha b hb with h | h <;> rcases hσ'.2 a ha b hb with h' | h'
    · exact .inl ⟨h, h'⟩
    · obtain rfl := hsame a ha b hb h h'
      exact .inl ⟨h, h'⟩
    · obtain rfl := hsame b hb a ha h h'
      exact .inl ⟨h, h'⟩
    · exact .inr ⟨h, h'⟩⟩
  have hsub : T ⊆ T' := inter_eq_left.1
    (eq_of_subset_of_ncard_le inter_subset_left (hmin _ ⟨hTT', hσI⟩) (toFinite _))
  refine ⟨hsub, fun x hx => ?_⟩
  rw [← hc' g hg]
  exact QuotientGroup.eq.2 (hH hsub (QuotientGroup.eq.1 hx))

/-- **Nullity of the pieces.**  If the simple elements are the image of those of a group whose
flag complex is finitely null, under an injective map onto the subgroup, so is each piece. -/
theorem isFinitelyNull_cosetPiece {P : Type*} [Group P] {f : P →* G}
    (hf : Function.Injective f) {J : Set P} {I : Set G} (hI : I = f '' J)
    (hJ : IsFinitelyNull (flag J)) {H : Subgroup G} (hH : f.range = H) (c : G ⧸ H) :
    IsFinitelyNull (cosetPiece I c) := by
  classical
  subst hH
  induction c using QuotientGroup.induction_on with | _ g => ?_
  have hinj : Function.Injective fun p => g * f p := (mul_right_injective g).comp hf
  convert hJ.map_injective hinj using 1
  refine PreAbstractSimplicialComplex.ext (Set.ext fun σ => ⟨fun ⟨hσ, hc⟩ => ?_, ?_⟩)
  · have hmem : ∀ v ∈ σ, ∃ p, g * f p = v := fun v hv => by
      obtain ⟨p, hp⟩ := QuotientGroup.eq.1 (hc v hv).symm
      exact ⟨p, by rw [hp, mul_inv_cancel_left]⟩
    refine ⟨σ.preimage _ hinj.injOn, ⟨?_, fun a ha b hb => ?_⟩, ?_⟩
    · obtain ⟨v, hv⟩ := hσ.1
      obtain ⟨p, rfl⟩ := hmem v hv
      exact ⟨p, Finset.mem_preimage.2 hv⟩
    · have h := hσ.2 _ (Finset.mem_preimage.1 ha) _ (Finset.mem_preimage.1 hb)
      simpa [hI, mul_assoc, ← map_inv, ← map_mul, hf.mem_set_image] using h
    · ext v
      simp only [Finset.mem_image, Finset.mem_preimage]
      exact ⟨fun ⟨p, hp, hpv⟩ => hpv ▸ hp, fun hv => by
        obtain ⟨p, rfl⟩ := hmem v hv
        exact ⟨p, hv, rfl⟩⟩
  · rintro ⟨τ, hτ, rfl⟩
    refine ⟨⟨hτ.1.image _, fun a ha b hb => ?_⟩, fun v hv => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hb
      simpa [hI, mul_assoc, ← map_inv, ← map_mul, hf.mem_set_image] using hτ.2 x hx y hy
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hv
      exact QuotientGroup.eq.2 ⟨x⁻¹, by simp⟩

end GarsideBaxter.Polyhedron
