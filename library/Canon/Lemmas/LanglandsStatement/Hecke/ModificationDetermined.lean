import Canon.Lemmas.LanglandsStatement.Hecke.ModificationBound
import Canon.Lemmas.LanglandsStatement.Hecke.ModificationClassCoords
import Canon.Lemmas.LanglandsStatement.Hecke.ModificationGlue

/-!
# Modifications and their coordinates

Isomorphic modifications have the same coordinates and, for a faithful representation, bounded
modifications with the same coordinates over the same point are isomorphic.  Every modification
is bounded by some number, and then by every larger one.

## Main results

* `LanglandsStatement.Modification.IsCoords.unique`
* `LanglandsStatement.Modification.IsCoords.isPush`
* `LanglandsStatement.Modification.exists_isCoords`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor HopfAlgebra BeilinsonDrinfeldGrassmannian ClassicalLanglands
open LanglandsStatement (offMap)

namespace ClassicalLanglands

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {I : Type u} [Fintype I] {R : Type u} [CommRing R] [Algebra k R]
  {H : Type u} [CommRing H] [HopfAlgebra k H] {A : Type u} [CommRing A] [Algebra k A]
  {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
  {f : R →ₐ[k] A}
  {N N' : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of A)).asOver (Spec (.of k)))}
  {off : MapOver (graphsComplementι (paramTuple x f)) (P.pullback (offToBase x f)) N}
  {off' : MapOver (graphsComplementι (paramTuple x f)) (P.pullback (offToBase x f)) N'}
  {n : ℕ} {c : Fin n → Fin n → H}

/-- Affine models of isomorphic modifications have the same lattice. -/
theorem IsAffineModel.rowsImage_eq (hc : FDComod.IsComatrix (k := k) c)
    (hg : (AlgHom.id k A).comp f = f) (m : MapOver (X ◁ algHomEquivSpec (AlgHom.id k A)) N' N)
    (hm : off'.hom ≫ m.hom = (offMap x P hg).hom ≫ off.hom)
    {r : AffineRestriction N (discι (paramTuple x f))} {φ} (h : IsAffineModel off r φ)
    {r' : AffineRestriction N' (discι (paramTuple x f))} {φ'} (h' : IsAffineModel off' r' φ') :
    φ'.rowsImage c = φ.rowsImage c := by
  obtain ⟨G, hG⟩ := h.exists_change hg m hm h'
  let _ : Algebra (discRing (paramTuple x f)) (discRing (paramTuple x f)) := Algebra.id _
  rw [rowsImage_eq_span hc (fun s => by rw [discHom_id]; rfl) φ φ' G (puncturedChange x P hg) hG]
  refine le_antisymm (Submodule.span_le.2 ?_) fun w hw => Submodule.subset_span ⟨w, hw, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    have e : (puncturedChange x P hg).toAlgHom ∘ w = w :=
      funext fun i => puncturedChange_id x P rfl hg (w i)
    show (puncturedChange x P hg).toAlgHom ∘ w ∈ φ.rowsImage c
    rw [e]
    exact hw
  · exact funext fun i => puncturedChange_id x P rfl hg (w i)

end ClassicalLanglands

namespace LanglandsStatement.Modification

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {I : Type u} [Fintype I] {R : Type u} [CommRing R] [Algebra k R]
  {H : Type u} [CommRing H] [HopfAlgebra k H] {A : Type u} [CommRing A] [Algebra k A]
  {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
  {n : ℕ} {c : Fin n → Fin n → H} {ι : Type u} [Fintype ι]
  {z : ι → (discTorsor x P (AlgHom.id k R)).rows c} {m : ℕ} {M M' : Modification A x P}
  {N N' : Submodule A (ι → A)}

/-- **Isomorphic modifications have the same coordinates.** -/
theorem IsCoords.unique (hc : FDComod.IsComatrix (k := k) c) (hp : IsPush (AlgHom.id k A) M M')
    (h : M.IsCoords z m N) (h' : M'.IsCoords z m N') : N = N' := by
  obtain ⟨f, S, o⟩ := M
  obtain ⟨f', S', o'⟩ := M'
  obtain ⟨hg, mp, hmp⟩ := hp
  obtain rfl : f = f' := (AlgHom.id_comp f).symm.trans hg
  obtain ⟨r, φ, hφ, -, -, rfl⟩ := h
  obtain ⟨r', φ', hφ', -, -, rfl⟩ := h'
  rw [hφ.rowsImage_eq hc hg mp hmp hφ']

/-- **For a faithful representation a bounded modification is determined by its coordinates.** -/
theorem IsCoords.isPush (hc : FDComod.IsComatrix (k := k) c)
    (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => c p.1 p.2) = ⊤)
    (hz : ∀ v, ∃ r, v - Fintype.linearCombination R z r ∈
      discKer (paramTuple x (AlgHom.id k R)) 0 ^ (2 * m) •
        (⊤ : Submodule (discRing (paramTuple x (AlgHom.id k R)))
          ((discTorsor x P (AlgHom.id k R)).rows c)))
    (hmap : M.map = M'.map) (h : M.IsCoords z m N) (h' : M'.IsCoords z m N) :
    IsPush (AlgHom.id k A) M M' := by
  obtain ⟨f, S, o⟩ := M
  obtain ⟨f', S', o'⟩ := M'
  obtain rfl : f = f' := hmap
  obtain ⟨r, φ, hφ, h1, h2, hN⟩ := h
  obtain ⟨r', φ', hφ', h1', h2', hN'⟩ := h'
  dsimp only at *
  have hI := isBandIdeal_discKer (paramTuple x f)
  have hz' := exists_sub_discFrame_mem hc hz f
  set F := ((discToPunctured x P f).toBaseAlgHom.toLinearMap.compLeft (Fin n)).comp
    ((discTorsor x P f).rows c).subtype
  have hL : ((discKer (paramTuple x f) 0 ^ m) • φ.rowsImage c).comap F =
      ((discKer (paramTuple x f) 0 ^ m) • φ'.rowsImage c).comap F :=
    le_antisymm
      (le_of_latticeCoords_le hz' (smul_top_le_comap h2) (smul_top_le_comap h2')
        (hN.symm.trans hN').le)
      (le_of_latticeCoords_le hz' (smul_top_le_comap h2') (smul_top_le_comap h2)
        (hN'.symm.trans hN).le)
  have hle : φ.rowsImage c ≤ φ'.rowsImage c := hI.le_of_smul_le_smul (m := m) fun w hw => by
    obtain ⟨u, hu, rfl⟩ := h1 hw
    have : (⟨u, hu⟩ : (discTorsor x P f).rows c) ∈
        ((discKer (paramTuple x f) 0 ^ m) • φ'.rowsImage c).comap F := hL ▸ hw
    exact this
  obtain ⟨G, hG⟩ := φ.exists_hom_of_rowsImage_le hI.injective hc htop φ' hle
  have hg : (AlgHom.id k A).comp f = f := AlgHom.id_comp f
  refine isPush_of_hom (M := ⟨f, S, o⟩) (M' := ⟨f, S', o'⟩) hg hφ hφ'
    { toAlgHom := G.toAlgHom
      isEquivariant := G.isEquivariant
      map_algebraMap := fun s => by rw [discHom_id]; exact G.map_algebraMap s } fun a => ?_
  rw [puncturedChange_id x P rfl hg]
  exact AlgHom.congr_fun hG a

/-- **Every modification is bounded by some number.** -/
theorem exists_isCoords (hc : FDComod.IsComatrix (k := k) c) (M : Modification A x P) :
    ∃ m₀, ∀ (m : ℕ) (ι : Type u) [Fintype ι] (z : ι → (discTorsor x P (AlgHom.id k R)).rows c),
      m₀ ≤ m → ∃ N, M.IsCoords z m N := by
  obtain ⟨r⟩ := exists_affineRestriction M.source (discι (paramTuple x M.map))
  obtain ⟨φ, hφ⟩ := exists_isAffineModel (P := P) M.off r
  have hI := isBandIdeal_discKer (paramTuple x M.map)
  obtain ⟨m₁, h₁⟩ := hI.exists_pow_smul_rowsImage_le hc (discToPunctured x P M.map) φ
  obtain ⟨m₂, h₂⟩ := hI.exists_pow_smul_rowsImage_le hc φ (discToPunctured x P M.map)
  refine ⟨max m₁ m₂, fun m ι _ z hm => ⟨_, r, φ, hφ, ?_, ?_, rfl⟩⟩
  · exact (Submodule.smul_mono (Ideal.pow_le_pow_right ((le_max_left _ _).trans hm)) le_rfl).trans
      h₁
  · exact (Submodule.smul_mono (Ideal.pow_le_pow_right ((le_max_right _ _).trans hm)) le_rfl).trans
      h₂

/-- A modification bounded by a number is bounded by every larger one. -/
theorem IsCoords.mono (h : M.IsCoords z m N) {m' : ℕ} (hm : m ≤ m') {ι' : Type u} [Fintype ι']
    (z' : ι' → (discTorsor x P (AlgHom.id k R)).rows c) : ∃ N', M.IsCoords z' m' N' := by
  obtain ⟨r, φ, hφ, h1, h2, -⟩ := h
  exact ⟨_, r, φ, hφ, (Submodule.smul_mono (Ideal.pow_le_pow_right hm) le_rfl).trans h1,
    (Submodule.smul_mono (Ideal.pow_le_pow_right hm) le_rfl).trans h2, rfl⟩

end LanglandsStatement.Modification
