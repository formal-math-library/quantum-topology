import Canon.Lemmas.GeometricCanonicalBasis.ClosedFiltration
import Canon.Lemmas.GeometricCanonicalBasis.FieldCell
import Canon.Lemmas.GeometricCanonicalBasis.PairChart

/-!
# The scheme of pairs of stable flags is paved by affine spaces

The fibre product of two schemes of representations with a stable flag is the disjoint union of
locally closed affine spaces, and the first of them are open (`exists_pairPaving`).
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry Limits

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {I Ω : Type u} [Finite I] {out inn : Ω → I} {k : Type u} [Field k] {m m' : ℕ} {d : I → ℕ}
  {ν : Fin m → I → ℕ} {ν' : Fin m' → I → ℕ} {T Z : Scheme.{u}}
  {a : Z ⟶ flagScheme out inn k d ν} {a' : Z ⟶ flagScheme out inn k d ν'}

/-- A pair of stable flags over a field lies in a cell. -/
theorem exists_hasCoord (w : a ≫ flagMap out inn k d ν = a' ≫ flagMap out inn k d ν')
    (e : ∀ i, (Σ r, Fin (ν' r i)) ≃ Fin (d i)) {K : Type u} [Field K] (f : Spec (.of K) ⟶ Z) :
    ∃ (p' : FlagPlacement d ν') (p : FlagPlacement d ν)
      (c' : ChartIndex out inn ν' → Γ(Spec (.of K), ⊤))
      (c : ChartIndex out inn ν → Γ(Spec (.of K), ⊤)), HasCoord a a' e p'.equiv p.equiv f c' c ∧
      (∀ i, IsCellMatrix level (p'.equiv i) (flagMatrix c' i)) ∧
      ∀ i, IsCellMatrix level (p.equiv i) (flagMatrix c i) := by
  obtain ⟨p', c', hc', hp'⟩ := (isStableFlag_flagPoint (f ≫ a')).exists_cell
  have hst : IsStableFlag ((f ≫ a') ≫ flagMap out inn k d ν') (flagPoint (f ≫ a)) := by
    have := isStableFlag_flagPoint (f ≫ a)
    rwa [Category.assoc, w, ← Category.assoc] at this
  obtain ⟨p, c, hc, hp⟩ := (hst.act (coordFrame p'.equiv e c')⁻¹).exists_cell
  exact ⟨p', p, c', c, ⟨hc', hc⟩, hp', hp⟩

/-- The height of a cell of pairs of flags. -/
noncomputable def pairHeight [Fintype I] (p : FlagPlacement d ν' × FlagPlacement d ν) : ℕ ×ₗ ℕ :=
  toLex (p.1.height, p.2.height)

/-- If a pair of flags over a field lies in the cell of `p` and in the chart of `q`, then `p` has a
lower height than `q`, or they are equal. -/
theorem HasCoord.pairHeight_lt_or_eq [Fintype I] {e : ∀ i, (Σ r, Fin (ν' r i)) ≃ Fin (d i)}
    {K : Type u} [Field K] {f : Spec (.of K) ⟶ Z} {p q : FlagPlacement d ν' × FlagPlacement d ν}
    {c' b' : ChartIndex out inn ν' → Γ(Spec (.of K), ⊤)}
    {c b : ChartIndex out inn ν → Γ(Spec (.of K), ⊤)}
    (h : HasCoord a a' e p.1.equiv p.2.equiv f c' c)
    (hp' : ∀ i, IsCellMatrix level (p.1.equiv i) (flagMatrix c' i))
    (hp : ∀ i, IsCellMatrix level (p.2.equiv i) (flagMatrix c i))
    (h' : HasCoord a a' e q.1.equiv q.2.equiv f b' b) : pairHeight p < pairHeight q ∨ p = q := by
  obtain ⟨p', p⟩ := p
  obtain ⟨q', q⟩ := q
  obtain hlt | rfl := h.snd.height_lt_or_eq hp' h'.snd
  · exact .inl (Prod.Lex.toLex_lt_toLex.2 (.inl hlt))
  · obtain rfl := h.snd.eq h'.snd
    obtain hlt | rfl := h.fst.height_lt_or_eq hp h'.fst
    · exact .inl (Prod.Lex.toLex_lt_toLex.2 (.inr ⟨rfl, hlt⟩))
    · exact .inr rfl

/-- **The scheme of pairs of stable flags is paved by affine spaces.** -/
theorem exists_pairPaving (hZ : IsPullback a a' (flagMap out inn k d ν) (flagMap out inn k d ν'))
    {e : ∀ i, (Σ r, Fin (ν' r i)) ≃ Fin (d i)} (he : ∀ i, Monotone fun b => level ((e i).symm b)) :
    ∃ ψ : ∀ p : FlagPlacement d ν' × FlagPlacement d ν,
        𝔸(CellIndex out inn e p.1.equiv p.2.equiv; Spec (.of k)) ⟶ Z, IsPaving ψ ∧
      ∀ p, ((ψ p ≫ a') ≫ flagMap out inn k d ν') ≫ (repSpace out inn k d ↘ Spec (.of k)) =
          (𝔸(CellIndex out inn e p.1.equiv p.2.equiv; Spec (.of k)) ↘ Spec (.of k)) ∧
        HasCoord a a' e p.1.equiv p.2.equiv (ψ p) (cellCoord' (AffineSpace.coord _))
          (cellCoord (AffineSpace.coord _)) := by
  have := Fintype.ofFinite I
  choose ψ himm hover hcoord hfac using
    fun p : FlagPlacement d ν' × FlagPlacement d ν => exists_pairCell hZ he p.1.equiv p.2.equiv
  choose U j b' b hj hb hfac' using
    fun p : FlagPlacement d ν' × FlagPlacement d ν => exists_pairChart hZ.w e p.1.equiv p.2.equiv
  have hcover (z : Z) : ∃ p, z ∈ Set.range (ψ p) := by
    obtain ⟨p', p, c', c, hc, h', h⟩ := exists_hasCoord hZ.w e (K := Z.residueField z)
      (Z.fromSpecResidueField z)
    obtain ⟨g, hg⟩ := hfac (p', p) _ c' c hc h' h
    obtain ⟨s⟩ : Nonempty (Spec (Z.residueField z)) := inferInstance
    exact ⟨(p', p), g s, (congrArg (fun f : Spec (Z.residueField z) ⟶ Z => f s) hg).trans
      (Z.fromSpecResidueField_apply z s)⟩
  have hsub (p) : Set.range (ψ p) ⊆ Set.range (j p) := by
    obtain ⟨g, hg⟩ := hfac' p (ψ p) _ _ (hcoord p)
    rintro _ ⟨y, rfl⟩
    exact ⟨g y, congrArg (fun f : _ ⟶ Z => f y) hg⟩
  have hheight (p q) (z : Z) (hp : z ∈ Set.range (ψ p)) (hq : z ∈ Set.range (j q)) :
      pairHeight p < pairHeight q ∨ p = q := by
    obtain ⟨y, rfl⟩ := hp
    let f := Scheme.fromSpecResidueField _ y
    have hf : Set.range (f ≫ ψ p) ⊆ Set.range (j q) := by
      rintro _ ⟨s, rfl⟩
      rwa [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
    have hq := (hb q).comp (IsOpenImmersion.lift (j q) (f ≫ ψ p) hf)
    rw [IsOpenImmersion.lift_fac] at hq
    refine ((hcoord p).comp f).pairHeight_lt_or_eq (K := Scheme.residueField _ y) (fun i => ?_)
      (fun i => ?_) hq
    · exact (congrArg (IsCellMatrix level _) (flagMatrix_comp f.appTop.hom _ i)).mpr
        ((isCellMatrix_cellCoord' _ i).map f.appTop.hom)
    · exact (congrArg (IsCellMatrix level _) (flagMatrix_comp f.appTop.hom _ i)).mpr
        ((isCellMatrix_cellCoord _ i).map f.appTop.hom)
  obtain ⟨h₁, h₂⟩ := exists_enumeration (fun p => (j p).isOpenEmbedding.isOpen_range) hsub hcover
    hheight
  exact ⟨ψ, ⟨himm, hcover, h₁, h₂⟩, fun p => ⟨hover p, hcoord p⟩⟩

end ComparisonTheorems.GeometricCanonicalBasis
