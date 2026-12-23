/-
The vertices of a tree of tori over Seifert fibred pieces.
-/
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.Small
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Kinds
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.PieceGroup
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.PieceStar
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.PieceTori

/-!
# Seifert vertices of a tree of tori

The group of a piece acts on the planes over its boundary tori as the stabiliser of its vertex acts
on the edges there.  If the piece is Seifert fibred, its group is a bordered Seifert group.  Over a
large base the vertex is a Seifert vertex with an orbit class for the fibre.  Otherwise the group is
commutative, or there are two planes and the vertex is a Klein vertex.

## Main results

* `UniversalPairing.isSeifertVertex_or_isKleinVertex`: the three cases.
-/

noncomputable section

open Set Function Topology MulAction
open Canon (Piece manifoldBoundary)
open Manifold3 (SeifertFibration)
open NormalSurfaces.TorusFamily (IsOrbitClass)
open NormalSurfaces.TorusUniqueness (IsToralPiece)
open NormalSurfaces.SeifertClass
open LowDimensionalTopology.SeifertBordered LowDimensionalTopology.Chambers

namespace UniversalPairing

section Group

variable {ε : Bool} {g r n : ℕ} {α : Fin r → ℕ} {β β' : Fin r → ℤ}

/-- The homomorphism that turns the fibres round. -/
theorem exists_reverseHom (h : β' = -β) :
    ∃ F : BorderedGroup ε g n α β →* BorderedGroup ε g n α β', F fibre = fibre⁻¹ ∧
      ∀ a, F (PresentedGroup.of (some a)) = PresentedGroup.of (some a) := by
  let f : Option (Gen ε g (r + n)) → BorderedGroup ε g n α β' := fun a =>
    a.elim fibre⁻¹ fun a => PresentedGroup.of (some a)
  have hbase : ∀ w, FreeGroup.lift f (liftWord w) =
      PresentedGroup.mk (borderedRels ε g n α β') (liftWord w) := fun w =>
    DFunLike.congr_fun (FreeGroup.ext_hom ((FreeGroup.lift f).comp liftWord)
      ((PresentedGroup.mk (borderedRels ε g n α β')).comp liftWord) fun a => by
        simp [liftWord, f, PresentedGroup.of]) w
  have hrel : ∀ W ∈ borderedRels ε g n α β, FreeGroup.lift f W = 1 := by
    rintro W (⟨a, rfl⟩ | rfl | ⟨i, rfl⟩)
    · have h1 := conj_fibre_bordered (α := α) (β := β') (PresentedGroup.of (some a))
      rw [sign_of] at h1
      simp only [map_mul, map_inv, map_zpow, FreeGroup.lift_apply_of, fibreGen, f, Option.elim]
      rw [show PresentedGroup.of (some a) * fibre⁻¹ * (PresentedGroup.of (some a))⁻¹ =
        (PresentedGroup.of (some a) * fibre * (PresentedGroup.of (some a))⁻¹)⁻¹ by group, h1]
      group
    · rw [hbase]
      exact mk_liftWord_baseWord
    · have h1 := PresentedGroup.one_of_mem (rels := borderedRels ε g n α β')
        (Or.inr (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
      simp only [map_mul, map_pow, map_zpow, FreeGroup.lift_apply_of, fibreGen, f, Option.elim,
        h, Pi.neg_apply] at h1 ⊢
      rw [← h1, inv_zpow', fibre]
      rfl
  exact ⟨PresentedGroup.toGroup hrel, PresentedGroup.toGroup.of _,
    fun a => PresentedGroup.toGroup.of _⟩

/-- A bordered Seifert group is that of the opposite invariants, with the fibre turned round. -/
theorem exists_reverseEquiv (h : β' = -β) :
    ∃ φ : BorderedGroup ε g n α β ≃* BorderedGroup ε g n α β', φ fibre = fibre⁻¹ ∧
      ∀ j, φ (periph j) = periph j := by
  obtain ⟨F, hF, hF'⟩ := exists_reverseHom (ε := ε) (g := g) (n := n) (α := α) h
  obtain ⟨G, hG, hG'⟩ := exists_reverseHom (ε := ε) (g := g) (n := n) (α := α)
    (β := β') (β' := β) (by rw [h, neg_neg])
  refine ⟨F.toMulEquiv G (PresentedGroup.ext fun a => ?_) (PresentedGroup.ext fun a => ?_), hF,
    fun j => hF' _⟩
  · rcases a with _ | a
    · show G (F fibre) = fibre
      rw [hF, map_inv, hG, inv_inv]
    · show G (F _) = _
      rw [hF', hG']
      rfl
  · rcases a with _ | a
    · show F (G fibre) = fibre
      rw [hG, map_inv, hF, inv_inv]
    · show F (G _) = _
      rw [hG', hF']
      rfl

end Group

variable {X V : Type*} [Group X] [MulAction X V] {T : SimpleGraph V} {v : V} {t : X}

/-- The fibre of a Seifert vertex may be turned round. -/
theorem IsSeifertVertex.inv (h : IsSeifertVertex T v t) : IsSeifertVertex T v t⁻¹ := by
  obtain ⟨ε, g, r, n, α, β, e, a, hL, hco, rfl, ha, hfix, hne⟩ := h
  obtain ⟨φ, hφ, hp⟩ := exists_reverseEquiv (ε := ε) (g := g) (n := n) (α := α) (β := β) rfl
  have hmem : ∀ j x, φ x ∈ peripheralSubgroup j ↔ x ∈ peripheralSubgroup j := fun j x => by
    rw [mem_peripheralSubgroup, mem_peripheralSubgroup]
    constructor
    · rintro ⟨p, q, hpq⟩
      refine ⟨p, -q, φ.injective ?_⟩
      rw [← hpq, map_mul, map_zpow, map_zpow, hp, hφ, inv_zpow', neg_neg]
    · rintro ⟨p, q, rfl⟩
      exact ⟨p, -q, by rw [map_mul, map_zpow, map_zpow, hp, hφ, inv_zpow']⟩
  refine ⟨ε, g, r, n, α, -β, e.trans φ, a, hL, fun i => (hco i).neg_right, ?_, ha, fun j k => ?_,
    hne⟩
  · rw [MulEquiv.symm_trans_apply, ← Subgroup.coe_inv, ← map_inv]
    refine congrArg (fun y => ((e.symm y : stabilizer X v) : X)) ?_
    rw [MulEquiv.symm_apply_eq, map_inv, hφ, inv_inv]
  · rw [hfix, MulEquiv.trans_apply, hmem]

section Planes

variable {P W : Type*} [Group P] [MulAction P W] {θ : P →* X} (hθ : Injective θ)
  (hrange : θ.range = stabilizer X v) {f : W → V} (hadj : ∀ w, T.Adj v (f w)) (hinj : Injective f)
  (hsurj : ∀ a, T.Adj v a → ∃ w, f w = a) (hsmul : ∀ k w, f (k • w) = θ k • f w)
include hθ hrange hadj hinj hsurj hsmul

/-- A vertex over a group with planes that is a bordered Seifert group is a Seifert vertex. -/
theorem isSeifertVertex_of_planes {ε : Bool} {g r n : ℕ} {α : Fin r → ℕ} {β : Fin r → ℤ}
    (e : P ≃* BorderedGroup ε g n α β) (hL : IsLarge ε g n α)
    (hco : ∀ i, IsCoprime (α i : ℤ) (β i)) {u : P} (hu : e u = fibre) {w : Fin n → W}
    (hw : ∀ j k, k • w j = w j ↔ e k ∈ peripheralSubgroup j)
    (hne : ∀ i j, ∀ k : P, k • w i = w j → i = j) (hcov : ∀ z, ∃ j, ∃ k : P, k • w j = z) :
    IsSeifertVertex T v (θ u) := by
  obtain ⟨k, hk⟩ : ∃ k : P ≃* stabilizer X v, ∀ x, (k x : X) = θ x :=
    ⟨(MonoidHom.ofInjective hθ).trans (MulEquiv.subgroupCongr hrange), fun _ => rfl⟩
  have hs : ∀ x : stabilizer X v, (x : X) = θ (k.symm x) := fun x => by
    rw [← hk, k.apply_symm_apply]
  refine ⟨ε, g, r, n, α, β, k.symm.trans e, fun j => f (w j), hL, hco, ?_, fun j => hadj _,
    fun j x => ?_, fun i j x hx => ?_, fun z hz => ?_⟩
  · rw [hs]
    refine congrArg θ ?_
    rw [MulEquiv.symm_trans_apply, MulEquiv.symm_symm, k.symm_apply_apply, ← hu,
      e.symm_apply_apply]
  · rw [hs, ← hsmul, hinj.eq_iff, hw]
    rfl
  · exact hne i j (k.symm x) (hinj (by rw [hsmul, ← hs, hx]))
  · obtain ⟨y, rfl⟩ := hsurj z hz
    obtain ⟨j, x, rfl⟩ := hcov y
    exact ⟨j, k x, by rw [hk, hsmul]⟩

/-- A vertex over a group with two planes, that it exchanges, is a Klein vertex if the group is not
commutative and the stabiliser of a plane is. -/
theorem isKleinVertex_of_planes {a b : W} (hab : a ≠ b) (htwo : ∀ z, z = a ∨ z = b) {k : P}
    (hk : k • a = b) (hcomm : ∀ x y : P, x • a = a → y • a = a → Commute x y)
    (hne : ∃ x y : P, ¬ Commute x y) : IsKleinVertex X T v := by
  have hv : ∀ x, θ x • v = v := fun x => mem_stabilizer_iff.1 (hrange ▸ ⟨x, rfl⟩)
  refine ⟨θ k, f a, hv k, hadj a, fun h => hab (hinj ?_), fun c hc => ?_, ?_⟩
  · rw [← hk, hsmul, h]
  · obtain ⟨z, rfl⟩ := hsurj c hc
    rw [← hsmul, hk]
    exact (htwo z).imp (congrArg f) (congrArg f)
  by_contra! hall
  have hcent : ∀ x : P, x • a = a → Commute x k := fun x hx => hθ (by
    rw [map_mul, map_mul]
    exact hall (θ x) (hv x) (by rw [← hsmul, hx]))
  have hsplit : ∀ x : P, ∃ y : P, y • a = a ∧ (x = y ∨ x = k * y) := fun x => by
    rcases htwo (x • a) with h | h
    · exact ⟨x, h, .inl rfl⟩
    · exact ⟨k⁻¹ * x, by rw [mul_smul, h, ← hk, inv_smul_smul], .inr (by group)⟩
  obtain ⟨x, y, hxy⟩ := hne
  obtain ⟨x', hx', hx⟩ := hsplit x
  obtain ⟨y', hy', hy⟩ := hsplit y
  have h1 := hcomm x' y' hx' hy'
  have h2 := hcent x' hx'
  have h3 := hcent y' hy'
  refine hxy ?_
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact h1
  · exact h2.mul_right h1
  · exact h3.symm.mul_left h1
  · exact (((Commute.refl k).mul_right h3.symm)).mul_left (h2.mul_right h1)

end Planes

/-- **The vertex over a Seifert fibred piece** is a Seifert vertex or a Klein vertex, unless its
group is commutative. -/
theorem isSeifertVertex_or_isKleinVertex {P : Type} [TopologicalSpace P] (hP : IsToralPiece P)
    {S : SeifertFibration P} {x : P} {u : FundamentalGroup P x} (hu : IsOrbitClass S u)
    {φ : FundamentalGroup P x →* X} (hφ : Injective φ) (hrange : φ.range = stabilizer X v)
    {f : Piece x (manifoldBoundary 3 P) → V} (hadj : ∀ w, T.Adj v (f w)) (hinj : Injective f)
    (hsurj : ∀ a, T.Adj v a → ∃ w, f w = a) (hf : ∀ g w, f (g • w) = φ g • f w) :
    IsSeifertVertex T v (φ u) ∨ IsKleinVertex X T v ∨
      ∀ a b : FundamentalGroup P x, Commute a b := by
  obtain ⟨ε, g, r, n, α, β, ψ, e, hn, hg, hα, hco, hψ, hdisj, hcov, -, hfib, hper⟩ :=
    exists_borderedGroup hP S x
  choose p hp using hper
  rw [TopManifold.boundary_eq_other_of_other hP.isOrientableManifold.1] at hcov
  obtain ⟨w, hw, hwinj, hwcov⟩ := exists_planes_of_tori ψ hψ hdisj hcov (1, 1) p
  have hw' : ∀ j k, k • w j = w j ↔ e k ∈ peripheralSubgroup j := fun j k => by
    rw [← mem_stabilizer_iff, hw, ← hp j, ← Subgroup.map_map, Subgroup.mem_map_equiv (f := e)]
    exact iff_of_eq (congrArg (· ∈ _) (e.symm_apply_apply _).symm)
  by_cases hcomm : ∀ a b : FundamentalGroup P x, Commute a b
  · exact .inr (.inr hcomm)
  rcases isLarge_or_sq_mem (β := β) hn hα hg with hL | ⟨j, hj, -⟩
  · left
    rcases hfib u hu with h | h
    · exact isSeifertVertex_of_planes hφ hrange hadj hinj hsurj hf e hL hco h hw' hwinj hwcov
    · have h1 := (isSeifertVertex_of_planes hφ hrange hadj hinj hsurj hf e hL hco (u := u⁻¹)
        (by rw [map_inv, h, inv_inv]) hw' hwinj hwcov).inv
      rwa [map_inv, inv_inv] at h1
  · right; left
    have hvb := isVirtuallyBoundary_of_finiteIndex (w j) (by
      rw [show stabilizer (FundamentalGroup P x) (w j) =
        (peripheralSubgroup j).comap e.toMonoidHom from Subgroup.ext fun k => hw' j k]
      exact ⟨by rw [Subgroup.index_comap_of_surjective _ e.surjective]; exact hj.index_ne_zero⟩)
    push Not at hcomm
    obtain ⟨a, b, hab, htwo, ⟨k, hk⟩, -⟩ := exists_two_planes hP hvb hcomm
    obtain ⟨E⟩ := TorusTheorem.nonempty_stabilizer_equiv hP a
    exact isKleinVertex_of_planes hφ hrange hadj hinj hsurj hf hab htwo hk
      (fun y z hy hz => congrArg Subtype.val (E.injective
        (show E (⟨y, hy⟩ * ⟨z, hz⟩) = E (⟨z, hz⟩ * ⟨y, hy⟩) by rw [map_mul, map_mul, mul_comm])))
      hcomm

end UniversalPairing
