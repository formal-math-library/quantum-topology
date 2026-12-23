import Canon.Lemmas.GeometricCanonicalBasis.FlagCoarsening

/-!
# Stable flags for a disjoint union of quivers

A representation of a disjoint union of two quivers is a pair of representations. The flags whose
steps grow first at the vertices of the first quiver and then at those of the second one are the
pairs of flags.

## Main definitions

* `restrictLeft`, `restrictRight`: the two parts of a representation.
* `unionType`: the type of these flags.

## Main results

* `isPullback_restrict`: the space of representations is a product.
* `exists_hom_flagScheme_union`: the scheme of the stable flags of this type is a fibre product.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits

namespace ComparisonTheorems.GeometricCanonicalBasis

section

variable {S : Scheme.{u}} {m m' n : ℕ} {μ : Fin m → ℕ} {μ' : Fin m' → ℕ} {π : Fin m → Fin m'}
  {s : Fin (m + 1) → Fin (m' + 1)} (h : ∀ r', ∑ r with π r = r', μ r = μ' r')
  (hs : ∀ r j, (s r).1 ≤ (π j).1 ↔ r.1 ≤ j.1)

include h hs

/-- Leaving out steps of a flag with zero quotients. -/
theorem BundleFlag.exists_fine (V : BundleFlag n μ' S) :
    ∃ U : BundleFlag n μ S, ∀ x r, U.sub x r = V.sub x (s r) := by
  obtain ⟨e, he⟩ := exists_equiv_sigma π h
  refine V.exists_reindex e.symm fun r j => ?_
  rw [← hs, ← he, e.apply_symm_apply]

/-- A flag is determined by its steps with nonzero quotients. -/
theorem BundleFlag.ext_of_step {s' : Fin (m' + 1) → Fin (m + 1)}
    (hs' : ∀ r j, (s' r).1 ≤ j.1 ↔ r.1 ≤ (π j).1) {V V' : BundleFlag n μ' S}
    (hV : ∀ x r, V.sub x (s r) = V'.sub x (s r)) : V = V' := by
  obtain ⟨e, he⟩ := exists_equiv_sigma π h
  have key (V : BundleFlag n μ' S) (x r) : V.sub x r = V.sub x (s (s' r)) := by
    obtain ⟨U, hU, b, hb⟩ := V.exists_basis x
    rw [hb x hU, hb x hU]
    refine congrArg _ (congrArg _ (Set.ext fun j => ?_))
    obtain ⟨j, rfl⟩ := e.surjective j
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, he, hs, hs']
  ext x r : 3
  rw [key V, key V', hV]

end

/-- An affine space is the product of two affine spaces if its coordinates are those of the two. -/
theorem isPullback_reindex {S : Scheme.{u}} {A B C : Type u} {b : B → A} {c : C → A}
    (h : (Sum.elim b c).Bijective) :
    IsPullback (AffineSpace.reindex b S) (AffineSpace.reindex c S) (𝔸(B; S) ↘ S) (𝔸(C; S) ↘ S) := by
  let e := Equiv.ofBijective _ h
  have hb (i : B) : e.symm (b i) = .inl i := e.symm_apply_apply (.inl i)
  have hc (i : C) : e.symm (c i) = .inr i := e.symm_apply_apply (.inr i)
  have hf {D : Type u} {d : D → A} {X : Scheme.{u}} {f : X ⟶ 𝔸(A; S)} {g : X ⟶ 𝔸(D; S)}
      (hfg : f ≫ AffineSpace.reindex d S = g) (i : D) :
      f.appTop (AffineSpace.coord S (d i)) = g.appTop (AffineSpace.coord S i) := by
    rw [← hfg, Scheme.Hom.comp_appTop]
    exact (congrArg f.appTop (AffineSpace.reindex_appTop_coord d S i)).symm
  refine ⟨⟨by simp⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => AffineSpace.homOfVector
    (s.fst ≫ 𝔸(B; S) ↘ S) fun a => Sum.elim (fun i => s.fst.appTop (AffineSpace.coord S i))
      (fun i => s.snd.appTop (AffineSpace.coord S i)) (e.symm a)) (fun s => ?_) (fun s => ?_)
        fun s f h₁ h₂ => ?_⟩⟩
  · refine AffineSpace.hom_ext (by simp) fun i => ?_
    rw [← hf rfl, AffineSpace.homOfVector_appTop_coord, hb, Sum.elim_inl]
  · refine AffineSpace.hom_ext (by simp [s.condition]) fun i => ?_
    rw [← hf rfl, AffineSpace.homOfVector_appTop_coord, hc, Sum.elim_inr]
  · refine AffineSpace.hom_ext (by rw [AffineSpace.homOfVector_over, ← h₁]; simp) fun a => ?_
    obtain ⟨i | i, rfl⟩ := e.surjective a
    · exact (hf h₁ i).trans (by simp)
    · exact (hf h₂ i).trans (by simp)

variable {I J Ω Ω' : Type u} {out inn : Ω → I} {out' inn' : Ω' → J} {k : Type u} [Field k]
  {t : I → ℕ} {w : J → ℕ} {m m' : ℕ} {T : Scheme.{u}}

variable (out inn out' inn' k t w) in
/-- The part of a representation of a disjoint union of quivers at the first quiver. -/
noncomputable def restrictLeft :
    repSpace (Sum.map out out') (Sum.map inn inn') k (Sum.elim t w) ⟶ repSpace out inn k t :=
  AffineSpace.reindex (fun a => ⟨Sum.inl a.1, a.2⟩) _

variable (out inn out' inn' k t w) in
/-- The part of a representation of a disjoint union of quivers at the second quiver. -/
noncomputable def restrictRight :
    repSpace (Sum.map out out') (Sum.map inn inn') k (Sum.elim t w) ⟶ repSpace out' inn' k w :=
  AffineSpace.reindex (fun a => ⟨Sum.inr a.1, a.2⟩) _

variable (out inn out' inn' k t w) in
/-- The space of representations of a disjoint union of quivers is a product. -/
theorem isPullback_restrict :
    IsPullback (restrictLeft out inn out' inn' k t w) (restrictRight out inn out' inn' k t w)
      (repSpace out inn k t ↘ Spec (.of k)) (repSpace out' inn' k w ↘ Spec (.of k)) := by
  refine isPullback_reindex ⟨?_, ?_⟩
  · rintro (⟨h, a⟩ | ⟨h, a⟩) (⟨h', a'⟩ | ⟨h', a'⟩) e <;> cases e <;> rfl
  · rintro ⟨h | h, a⟩
    exacts [⟨.inl ⟨h, a⟩, rfl⟩, ⟨.inr ⟨h, a⟩, rfl⟩]

/-- Restriction to the left quiver keeps the matrices of its arrows. -/
theorem pointMatrix_restrictLeft
    (z : T ⟶ repSpace (Sum.map out out') (Sum.map inn inn') k (Sum.elim t w)) (h : Ω) :
    pointMatrix (z ≫ restrictLeft out inn out' inn' k t w) h = pointMatrix z (Sum.inl h) := by
  ext a b
  exact congrArg z.appTop (AffineSpace.reindex_appTop_coord _ _ _)

/-- Restriction to the right quiver keeps the matrices of its arrows. -/
theorem pointMatrix_restrictRight
    (z : T ⟶ repSpace (Sum.map out out') (Sum.map inn inn') k (Sum.elim t w)) (h : Ω') :
    pointMatrix (z ≫ restrictRight out inn out' inn' k t w) h = pointMatrix z (Sum.inr h) := by
  ext a b
  exact congrArg z.appTop (AffineSpace.reindex_appTop_coord _ _ _)

variable (ν : Fin m → I → ℕ) (ν' : Fin m' → J → ℕ)

/-- The type of the flags of representations of a disjoint union of quivers that consist of a flag
for the first quiver and a flag for the second one. -/
def unionType : Fin (m + m') → I ⊕ J → ℕ :=
  Fin.append (fun r => Sum.elim (ν r) 0) fun r => Sum.elim 0 (ν' r)

/-- The total dimension of the union of two flag types is made up of the two total dimensions. -/
theorem sum_unionType : ∑ r, unionType ν ν' r = Sum.elim (∑ r, ν r) (∑ r, ν' r) := by
  rw [Fin.sum_univ_add]
  ext (i | j) <;> simp [unionType]

variable {ν ν'}

/-- At a left vertex, the dimensions of `ν` spread over all steps are those of the union. -/
theorem sum_unionType_inl (i : I) (r' : Fin (m + m')) :
    ∑ r with Fin.castAdd m' r = r', ν r i = unionType ν ν' r' (.inl i) := by
  induction r' using Fin.addCases with
  | left r => simp [unionType, Finset.sum_filter]
  | right r =>
    have (j : Fin m) : Fin.castAdd m' j ≠ Fin.natAdd m r := fun h => by
      have := congrArg Fin.val h
      simp at this
      omega
    simp [unionType, this]

/-- At a right vertex, the dimensions of `ν'` spread over all steps are those of the union. -/
theorem sum_unionType_inr (j : J) (r' : Fin (m + m')) :
    ∑ r with Fin.natAdd m r = r', ν' r j = unionType ν ν' r' (.inr j) := by
  induction r' using Fin.addCases with
  | left r =>
    have (j : Fin m') : Fin.natAdd m j ≠ Fin.castAdd m' r := fun h => by
      have := congrArg Fin.val h
      simp at this
      omega
    simp [unionType, this]
  | right r => simp [unionType, Finset.sum_filter]

variable [Finite I] [Finite J]

/-- A stable flag of type `unionType ν ν'` for a disjoint union of quivers is the same as a stable
flag of type `ν` for the first quiver and one of type `ν'` for the second one. -/
theorem exists_hom_flagScheme_union :
    ∃ (a : flagScheme (Sum.map out out') (Sum.map inn inn') k (Sum.elim t w) (unionType ν ν') ⟶
        flagScheme out inn k t ν)
      (b : flagScheme (Sum.map out out') (Sum.map inn inn') k (Sum.elim t w) (unionType ν ν') ⟶
        flagScheme out' inn' k w ν'),
      a ≫ flagMap out inn k t ν = flagMap _ _ k _ _ ≫ restrictLeft out inn out' inn' k t w ∧
      b ≫ flagMap out' inn' k w ν' = flagMap _ _ k _ _ ≫ restrictRight out inn out' inn' k t w ∧
      ∀ ⦃T : Scheme.{u}⦄ (x : T ⟶ flagScheme out inn k t ν) (y : T ⟶ flagScheme out' inn' k w ν')
        (z : T ⟶ repSpace (Sum.map out out') (Sum.map inn inn') k (Sum.elim t w)),
        x ≫ flagMap out inn k t ν = z ≫ restrictLeft out inn out' inn' k t w →
          y ≫ flagMap out' inn' k w ν' = z ≫ restrictRight out inn out' inn' k t w →
            ∃! l : T ⟶ flagScheme (Sum.map out out') (Sum.map inn inn') k (Sum.elim t w)
              (unionType ν ν'), l ≫ a = x ∧ l ≫ b = y ∧ l ≫ flagMap _ _ k _ _ = z := by
  let E := flagScheme (Sum.map out out') (Sum.map inn inn') k (Sum.elim t w) (unionType ν ν')
  let V := flagPoint (𝟙 E)
  choose U hU using fun i => (V (.inl i)).exists_fine (π := Fin.castAdd m')
    (s := fun r => ⟨r, by omega⟩) (sum_unionType_inl i) fun r j => Iff.rfl
  choose U' hU' using fun i => (V (.inr i)).exists_fine (π := Fin.natAdd m)
    (s := fun r => ⟨m + r, by omega⟩) (sum_unionType_inr i) fun r j => by simp
  have hst : IsStableFlag (flagMap _ _ k _ _ ≫ restrictLeft out inn out' inn' k t w) U := by
    intro x r h v hv
    rw [hU] at hv ⊢
    rw [pointMatrix_restrictLeft, ← Category.id_comp (flagMap _ _ _ _ _)]
    exact isStableFlag_flagPoint (𝟙 E) x _ (.inl h) v hv
  have hst' : IsStableFlag (flagMap _ _ k _ _ ≫ restrictRight out inn out' inn' k t w) U' := by
    intro x r h v hv
    rw [hU'] at hv ⊢
    rw [pointMatrix_restrictRight, ← Category.id_comp (flagMap _ _ _ _ _)]
    exact isStableFlag_flagPoint (𝟙 E) x _ (.inr h) v hv
  obtain ⟨a, ha, rfl⟩ := hst.exists_flagPoint_eq
  obtain ⟨b, hb, rfl⟩ := hst'.exists_flagPoint_eq
  have ha' {T : Scheme.{u}} (l : T ⟶ E) (i x r) :
      (flagPoint (l ≫ a) i).sub x r = (flagPoint l (.inl i)).sub x ⟨r, by omega⟩ := by
    rw [flagPoint_comp, ← Category.comp_id l, flagPoint_comp, Category.comp_id]
    change Submodule.span _ _ = Submodule.span _ _
    rw [hU]
    rfl
  have hb' {T : Scheme.{u}} (l : T ⟶ E) (i x r) :
      (flagPoint (l ≫ b) i).sub x r = (flagPoint l (.inr i)).sub x ⟨m + r, by omega⟩ := by
    rw [flagPoint_comp, ← Category.comp_id l, flagPoint_comp, Category.comp_id]
    change Submodule.span _ _ = Submodule.span _ _
    rw [hU']
    rfl
  refine ⟨a, b, ha, hb, fun T x y z hx hy => ?_⟩
  choose W hW using fun i => (flagPoint x i).exists_coarse (π := Fin.castAdd m')
    (s := fun r => ⟨r ⊓ m, by omega⟩) (sum_unionType_inl (ν' := ν') i) fun r j => by simp
  choose W' hW' using fun i => (flagPoint y i).exists_coarse (π := Fin.natAdd m)
    (s := fun r => ⟨r - m, by omega⟩) (sum_unionType_inr (ν := ν) i) fun r j => by simp; omega
  let W'' : ∀ v : I ⊕ J, BundleFlag (Sum.elim t w v) (fun r => unionType ν ν' r v) T :=
    Sum.rec W W'
  have hst'' : IsStableFlag z W'' := by
    rintro s r (h | h) v hv
    · change v ∈ (W (out h)).sub s r at hv
      change _ ∈ (W (inn h)).sub s r
      rw [hW] at hv ⊢
      rw [← pointMatrix_restrictLeft, ← hx]
      exact isStableFlag_flagPoint x s _ h v hv
    · change v ∈ (W' (out' h)).sub s r at hv
      change _ ∈ (W' (inn' h)).sub s r
      rw [hW'] at hv ⊢
      rw [← pointMatrix_restrictRight, ← hy]
      exact isStableFlag_flagPoint y s _ h v hv
  obtain ⟨l, hl, hl'⟩ := hst''.exists_flagPoint_eq
  have hla : l ≫ a = x := by
    refine hom_flagScheme_ext (by rw [Category.assoc, ha, ← Category.assoc, hl, hx]) fun i => ?_
    ext s r : 3
    rw [ha', hl']
    refine (hW i s _).trans (congrArg _ (Fin.ext ?_))
    simp; omega
  have hlb : l ≫ b = y := by
    refine hom_flagScheme_ext (by rw [Category.assoc, hb, ← Category.assoc, hl, hy]) fun i => ?_
    ext s r : 3
    rw [hb', hl']
    refine (hW' i s _).trans (congrArg _ (Fin.ext ?_))
    simp
  refine ⟨l, ⟨hla, hlb, hl⟩, fun l' ⟨h₁, h₂, h₃⟩ => hom_flagScheme_ext (h₃.trans hl.symm) ?_⟩
  rintro (i | j)
  · refine BundleFlag.ext_of_step (π := Fin.castAdd m') (s := fun r => ⟨r, by omega⟩)
      (s' := fun r => ⟨r ⊓ m, by omega⟩) (sum_unionType_inl i) (fun r j => Iff.rfl)
      (fun r j => by simp) fun s r => ?_
    rw [← ha', ← ha', h₁, hla]
  · refine BundleFlag.ext_of_step (π := Fin.natAdd m) (s := fun r => ⟨m + r, by omega⟩)
      (s' := fun r => ⟨r - m, by omega⟩) (sum_unionType_inr j) (fun r j => by simp)
      (fun r j => by simp; omega) fun s r => ?_
    rw [← hb', ← hb', h₂, hlb]

end ComparisonTheorems.GeometricCanonicalBasis
