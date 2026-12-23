/-
The determinant line of a disjoint union and the sum of the cohomology groups of its parts.
-/
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.GluedLines
import Canon.Lemmas.RelativeCohomology.ClopenCover
import Canon.Lemmas.RelativeCohomology.TwoPoints

/-!
# The determinant line of a disjoint union

The cohomology of a disjoint union of pairs of spaces is the sum of that of the pairs.  So bases for
the two parts give bases for the union, and the determinant line of the union is the tensor product
of those of the parts: at the joined bases the coordinate of a product is the product of the
coordinates, with the sign that exchanges a factor of the first line with the second line.  The
natural isomorphism for a disjoint union of surfaces is this one.

## Main results

* `StatementNotions.OpenModuli.IsPairGluing.bijective_restrictParts`: the cohomology of a disjoint
  union.
* `StatementNotions.OpenModuli.IsPairGluing.isLineProduct_iff_joinBasis`: products in the determinant
  line of a disjoint union.
* `FurtherNotions.OpenClosedModuli.isUnionIso_iff_joinBasis`: the natural isomorphism for a disjoint
  union of surfaces.
-/

open AlgebraicTopology ChainFactorization DetCohomology Function Module FurtherNotions.OpenClosedModuli
  Set StatementNotions.OpenModuli TensorProduct

universe u v w

noncomputable section

namespace StatementNotions.OpenModuli

/-- Coordinates do not depend on how the numbers of members of the bases are written. -/
theorem linePower.apply_reindex {K : Type v} [CommRing K] {d : ℤ} {V W : Type w} [AddCommGroup V]
    [AddCommGroup W] (s : linePower K d V W) {m m' n n' : ℕ} (hm : m = m') (hn : n = n')
    (b : Basis (Fin m) ℤ V) (c : Basis (Fin n) ℤ W) :
    s.1 m' n' (b.reindex (finCongr hm)) (c.reindex (finCongr hn)) = s.1 m n b c := by
  subst hm hn
  simp

/-- Values of orientations do not depend on how the numbers of members of the bases are written. -/
theorem PairOrientation.apply_reindex {S : Type u} [TopologicalSpace S] {A : Set S}
    (o : PairOrientation A) {m m' n n' : ℕ} (hm : m = m') (hn : n = n') (b : Basis (Fin m) ℤ _)
    (c : Basis (Fin n) ℤ _) :
    o.1 m' n' (b.reindex (finCongr hm)) (c.reindex (finCongr hn)) = o.1 m n b c := by
  subst hm hn
  simp

namespace IsPairGluing

variable {S T Z : Type} [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace Z] {A : Set S}
  {B : Set T} {C : Set Z} {f : C(S, Z)} {g : C(T, Z)}

/-- A class that vanishes on the second piece restricts to zero there. -/
theorem map_right_union (h : IsPairGluing A B C f g) (k : ℕ)
    (w : relativeCohomology ℤ Z ℤ (C ∪ range g) k) :
    relativeCohomology.map ℤ ℤ k g h.mapsTo_right
      (relativeCohomology.map ℤ ℤ k (.id Z) (fun _ hz => .inl hz) w) = 0 := by
  have := relativeCohomology.subsingleton_of_forall_mem ℤ ℤ (X := T) (S := univ)
    (fun y => mem_univ y) k
  have e := relativeCohomology.map_map ℤ ℤ k g (.id T) (S := B) (T := univ) (U := C ∪ range g)
    (fun y _ => .inr ⟨y, rfl⟩) (fun y _ => mem_univ y) w fun y hy => .inr ⟨y, rfl⟩
  refine (relativeCohomology.map_map ℤ ℤ k (.id Z) g (fun _ hz => .inl hz) h.mapsTo_right w
    fun y _ => .inr ⟨y, rfl⟩).trans ?_
  exact e.symm.trans ((congrArg _ (Subsingleton.elim _ 0)).trans (map_zero _))

variable (h : IsPairGluing A B C f g) (hd : ∀ x y, f x ≠ g y)

/-- The restrictions of cohomology classes to the two parts of a disjoint union. -/
def restrictParts (k : ℕ) : relativeCohomology ℤ Z ℤ C k →ₗ[ℤ]
    relativeCohomology ℤ S ℤ A k × relativeCohomology ℤ T ℤ B k :=
  (relativeCohomology.map ℤ ℤ k f (h.symm hd).mapsTo_right).prod
    (relativeCohomology.map ℤ ℤ k g h.mapsTo_right)

/-- An extension by zero is zero on the second part. -/
theorem restrictParts_union (k : ℕ) (w : relativeCohomology ℤ Z ℤ (C ∪ range g) k) :
    h.restrictParts hd k (relativeCohomology.map ℤ ℤ k (.id Z) (fun _ hz => .inl hz) w) =
      (relativeCohomology.map ℤ ℤ k f h.mapsTo_left w, 0) :=
  Prod.ext (relativeCohomology.map_map ℤ ℤ k (.id Z) f _ _ w h.mapsTo_left) (h.map_right_union k w)

/-- **The cohomology of a disjoint union** is the sum of that of its parts. -/
theorem bijective_restrictParts {k : ℕ} (hk : k < 2) : Bijective (h.restrictParts hd k) := by
  have e : range f = (range g)ᶜ := by
    ext z
    refine ⟨?_, (h.mem_range z).resolve_right⟩
    rintro ⟨x, rfl⟩ ⟨y, hy⟩
    exact hd x y hy.symm
  have hf : IsClopen (range f) :=
    ⟨e ▸ h.right.isOpen_range.isClosed_compl, h.left.isOpen_range⟩
  have hg : IsClopen (range g) := by
    rw [← compl_compl (range g), ← e]
    exact hf.compl
  refine ⟨fun c c' hc => relativeCohomology.eq_of_map_eq_of_map_eq k f g h.left.isEmbedding hf
    h.right.isEmbedding hg (e ▸ disjoint_compl_left) h.mem_range _
    (fun x hx => (h.mem_left x).2 (.inl hx)) _ (fun y hy => (h.mem_right y).2 hy)
    (congrArg Prod.fst hc) (congrArg Prod.snd hc), ?_⟩
  rintro ⟨x, y⟩
  obtain ⟨v, rfl⟩ := (h.bijective_map_left k hk).2 x
  obtain ⟨w, rfl⟩ := ((h.symm hd).bijective_map_left k hk).2 y
  refine ⟨relativeCohomology.map ℤ ℤ k (.id Z) (fun _ hz => .inl hz) v +
    relativeCohomology.map ℤ ℤ k (.id Z) (fun _ hz => .inl hz) w, ?_⟩
  rw [map_add, h.restrictParts_union hd]
  refine (congrArg (_ + ·) (congrArg Prod.swap ((h.symm hd).restrictParts_union
    (fun y x hyx => hd x y hyx.symm) k w))).trans ?_
  simp

/-- The basis of the cohomology of a disjoint union that bases for the two parts give. -/
def joinBasis {k : ℕ} (hk : k < 2) {p q : ℕ} (x : Basis (Fin p) ℤ (relativeCohomology ℤ S ℤ A k))
    (y : Basis (Fin q) ℤ (relativeCohomology ℤ T ℤ B k)) :
    Basis (Fin (p + q)) ℤ (relativeCohomology ℤ Z ℤ C k) :=
  ((x.prod y).map (LinearEquiv.ofBijective _ (h.bijective_restrictParts hd hk)).symm).reindex
    finSumFinEquiv

theorem restrictParts_joinBasis {k : ℕ} (hk : k < 2) {p q : ℕ}
    (x : Basis (Fin p) ℤ (relativeCohomology ℤ S ℤ A k))
    (y : Basis (Fin q) ℤ (relativeCohomology ℤ T ℤ B k)) (i : Fin p ⊕ Fin q) :
    h.restrictParts hd k (h.joinBasis hd hk x y (finSumFinEquiv i)) = x.prod y i := by
  rw [joinBasis, Basis.reindex_apply, Equiv.symm_apply_apply, Basis.map_apply]
  exact (LinearEquiv.ofBijective _ (h.bijective_restrictParts hd hk)).apply_symm_apply _

theorem isExtension_joinBasis {k : ℕ} (hk : k < 2) {p q : ℕ}
    (x : Basis (Fin p) ℤ (relativeCohomology ℤ S ℤ A k))
    (y : Basis (Fin q) ℤ (relativeCohomology ℤ T ℤ B k)) (i : Fin p) :
    IsExtension f g (x i) (h.joinBasis hd hk x y (i.castAdd q)) := by
  obtain ⟨w, hw⟩ := (h.bijective_map_left k hk).2 (x i)
  refine ⟨h.mapsTo_left, w, hw, (h.bijective_restrictParts hd hk).1 ?_⟩
  refine (h.restrictParts_union hd k w).trans (Eq.trans ?_
    (h.restrictParts_joinBasis hd hk x y (.inl i)).symm)
  rw [hw]
  exact Prod.ext (Basis.prod_apply_inl_fst ..).symm (Basis.prod_apply_inl_snd ..).symm

theorem isRestriction_joinBasis {k : ℕ} (hk : k < 2) {p q : ℕ}
    (x : Basis (Fin p) ℤ (relativeCohomology ℤ S ℤ A k))
    (y : Basis (Fin q) ℤ (relativeCohomology ℤ T ℤ B k)) (i : Fin q) :
    IsRestriction g (h.joinBasis hd hk x y (i.natAdd p)) (y i) :=
  ⟨h.mapsTo_right, (congrArg Prod.snd (h.restrictParts_joinBasis hd hk x y (.inr i))).trans
    (Basis.prod_apply_inr_snd ..)⟩

variable {p q t e : ℕ} (x₀ : Basis (Fin p) ℤ (relativeCohomology ℤ S ℤ A 0))
  (x₁ : Basis (Fin t) ℤ (relativeCohomology ℤ S ℤ A 1))
  (y₀ : Basis (Fin q) ℤ (relativeCohomology ℤ T ℤ B 0))
  (y₁ : Basis (Fin e) ℤ (relativeCohomology ℤ T ℤ B 1))

/-- The joined bases are adapted to the exact sequence of the disjoint union, in which the
connecting map is zero. -/
theorem isAdapted_joinBasis :
    IsAdapted (A := A) (B := B) (C := C) f g p q 0 t e x₀ (x₁.reindex (finCongr (zero_add t).symm))
      (y₀.reindex (finCongr (zero_add q).symm)) y₁ (h.joinBasis hd two_pos x₀ y₀)
      (h.joinBasis hd one_lt_two x₁ y₁) := by
  refine ⟨h.isExtension_joinBasis hd _ x₀ y₀, fun k => ?_, fun k => k.elim0, fun k => ?_,
    h.isRestriction_joinBasis hd _ x₁ y₁⟩
  · convert h.isRestriction_joinBasis hd two_pos x₀ y₀ k using 1
    rw [Basis.reindex_apply]
    congr 1
    ext
    simp
  · convert h.isExtension_joinBasis hd one_lt_two x₁ y₁ k using 1
    rw [Basis.reindex_apply]
    congr 1
    ext
    simp

variable {K : Type u} [CommRing K] {d : ℤ} [Nonempty (Res (relCoboundary A))]
  [Nonempty (Res (relCoboundary B))]

/-- **The determinant line of a disjoint union** is the tensor product of those of its parts: at the
joined bases, the coordinate of a product is the product of the coordinates, up to the sign that
exchanges `(det H¹(S, A))⁻¹` with the line of `(T, B)`. -/
theorem isLineProduct_iff_joinBasis {s : pairLine K d A} {s' : pairLine K d B}
    {s'' : pairLine K d C} : IsLineProduct f g s s' s'' ↔
      s''.1 _ _ (h.joinBasis hd two_pos x₀ y₀) (h.joinBasis hd one_lt_two x₁ y₁) =
        (d * (t * (q + e))).negOnePow • (s'.1 _ _ y₀ y₁ * s.1 _ _ x₀ x₁) := by
  have key : ∀ {r : pairLine K d C},
      r.1 _ _ (h.joinBasis hd two_pos x₀ y₀) (h.joinBasis hd one_lt_two x₁ y₁) =
        (d * (t * (q + e))).negOnePow • (s'.1 _ _ y₀ y₁ * s.1 _ _ x₀ x₁) →
          IsLineProduct f g s s' r := fun hr =>
    ⟨p, q, 0, t, e, _, _, _, _, _, _, h.isAdapted_joinBasis hd x₀ x₁ y₀ y₁, hr.trans
      (congrArg _ (congrArg₂ (· * ·)
        (by simpa using (linePower.apply_reindex s' (zero_add q).symm rfl y₀ y₁).symm)
        (by simpa using (linePower.apply_reindex s rfl (zero_add t).symm x₀ x₁).symm)))⟩
  refine ⟨fun H => ?_, key⟩
  obtain ⟨r, hr⟩ := linePower.exists_apply_eq (K := K) (d := d) (h.joinBasis hd two_pos x₀ y₀)
    (h.joinBasis hd one_lt_two x₁ y₁) ((d * (t * (q + e))).negOnePow •
      (s'.1 _ _ y₀ y₁ * s.1 _ _ x₀ x₁))
  obtain ⟨a⟩ := Orientation.nonempty_of_res (Classical.arbitrary (Res (relCoboundary A)))
  obtain ⟨b⟩ := Orientation.nonempty_of_res (Classical.arbitrary (Res (relCoboundary B)))
  obtain ⟨c, hc⟩ := h.exists_isGlued a.toPair b.toPair
  obtain ⟨u, hu⟩ := a.toPair.exists_powerEquiv K d
  obtain ⟨v, hv⟩ := b.toPair.exists_powerEquiv K d
  obtain ⟨k, rfl⟩ := u.surjective s
  obtain ⟨l, rfl⟩ := v.surjective s'
  have e {r : pairLine K d C} := h.isLineProduct_iff (s'' := r) hc (hu k) (hv l)
  rw [e.1 H, ← e.1 (key hr)]
  exact hr

end IsPairGluing

end StatementNotions.OpenModuli

namespace FurtherNotions.OpenClosedModuli

variable {L K : Type u} [CommRing K] {d : ℤ} {α α' β β' : OpenClosedBoundary L} {n : ℕ}
  {X : OpenClosedFamily α α' n} {Y : OpenClosedFamily β β' n}
  {Z : OpenClosedFamily (α.union β) (α'.union β') n}
  {i : ExtendedSimplex n → X.carrier → Z.carrier} {j : ExtendedSimplex n → Y.carrier → Z.carrier}

theorem totalMap_ne (h : OpenClosedFamily.IsUnion X Y Z i j) (p q) :
    totalMap h.right.1.1 p ≠ totalMap h.left.1.1 q := by
  obtain ⟨b, y⟩ := p
  obtain ⟨b', x⟩ := q
  intro hxy
  obtain ⟨rfl, hxy⟩ := Prod.mk.inj hxy
  exact h.ne b x y hxy.symm

/-- **The natural isomorphism for a disjoint union** `Z` of `X` and `Y` comes from the sum of
cohomology groups `H(Z, ∂Z) = H(Y, ∂Y) ⊕ H(X, ∂X)`, relative to the outgoing boundaries: in the
lines of these groups, the coordinate of the image of `s ⊗ₜ t` at joined bases is the product of the
coordinates of `s` and `t`, up to the sign that exchanges `(det H¹(Y, ∂Y))⁻¹` with the line of
`(X, ∂X)`. -/
theorem isUnionIso_iff_joinBasis (h : OpenClosedFamily.IsUnion X Y Z i j)
    {φ : surfaceLine K d X.outgoingPart ⊗[K] surfaceLine K d Y.outgoingPart ≃ₗ[K]
      surfaceLine K d Z.outgoingPart} :
    IsUnionIso h φ ↔ ∀ s t s' t' u, IsEndRelative X s s' → IsEndRelative Y t t' →
      IsEndRelative Z (φ (s ⊗ₜ t)) u → ∀ {p q r e : ℕ}
        (y₀ : Basis (Fin p) ℤ (relativeCohomology ℤ _ ℤ (outgoingEnds Y) 0))
        (x₀ : Basis (Fin q) ℤ (relativeCohomology ℤ _ ℤ (outgoingEnds X) 0))
        (y₁ : Basis (Fin r) ℤ (relativeCohomology ℤ _ ℤ (outgoingEnds Y) 1))
        (x₁ : Basis (Fin e) ℤ (relativeCohomology ℤ _ ℤ (outgoingEnds X) 1)),
        u.1 _ _ ((isPairGluing_union h).joinBasis (totalMap_ne h) two_pos y₀ x₀)
          ((isPairGluing_union h).joinBasis (totalMap_ne h) one_lt_two y₁ x₁) =
            (d * (r * (q + e))).negOnePow • (s'.1 _ _ x₀ x₁ * t'.1 _ _ y₀ y₁) := by
  have H := isPairGluing_union h
  constructor
  · intro hφ s t s' t' u hs ht hu p q r e y₀ x₀ y₁ x₁
    exact (H.isLineProduct_iff_joinBasis (totalMap_ne h) y₀ y₁ x₀ x₁).1
      ((hφ φ).1 rfl t s t' s' u ht hs hu)
  · intro hφ
    obtain ⟨ψ, hψ, -⟩ := existsUnique_isUnionIso K d h
    have e : φ = ψ := (hψ φ).2 fun t s t' s' u ht hs hu => by
      obtain ⟨_, _, ⟨x₀⟩, ⟨x₁⟩⟩ := exists_bases_outgoingEnds X
      obtain ⟨_, _, ⟨y₀⟩, ⟨y₁⟩⟩ := exists_bases_outgoingEnds Y
      exact (H.isLineProduct_iff_joinBasis (totalMap_ne h) y₀ y₁ x₀ x₁).2
        (hφ s t s' t' u hs ht hu y₀ x₀ y₁ x₁)
    exact e ▸ hψ

end FurtherNotions.OpenClosedModuli
