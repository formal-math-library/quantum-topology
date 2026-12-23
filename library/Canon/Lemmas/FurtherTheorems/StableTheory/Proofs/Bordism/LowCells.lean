/-
Maps of closed four-manifolds which factor through a complex of dimension three.
-/
import Canon.Lemmas.Bordism.SingularBordism
import Canon.Lemmas.FurtherTheorems.StableTheory.Bordism.CellRemoval
import Canon.Lemmas.FurtherTheorems.StableTheory.Proofs.Bordism.CellPush

/-!
# Maps which factor through a complex of dimension three

A map of a closed oriented four-manifold to a path connected space which factors through the
complex of finitely many singular simplices, and misses the barycentres of the simplices of
dimension four, is bordant to a constant map: the simplices are removed one after the other,
beginning with those of the highest dimension.

## Main definitions and results

* `FurtherTheorems.StableTheory.IsFaceClosed`: finite sets of cells which contain all faces.
* `FurtherTheorems.StableTheory.exists_isBordantMap_const`: the bordism to a constant map.
-/

open scoped Manifold
open Set Function BordismB

noncomputable section

namespace FurtherTheorems.StableTheory

variable {X : Type} [TopologicalSpace X]

/-- A finite set of cells which contains the faces of its cells. -/
def IsFaceClosed (S : Finset (Cell X)) : Prop :=
  ∀ τ ∈ S, ∀ (j : ℕ) (φ : Fin (j + 1) → Fin (τ.1 + 1)), StrictMono φ →
    (⟨j, face τ.2 φ⟩ : Cell X) ∈ S

/-- A cell of the highest dimension is not a face of another one. -/
theorem IsFaceClosed.isTop {S : Finset (Cell X)} (hS : IsFaceClosed S) {σ : Cell X} (hσ : σ ∈ S)
    (hmax : ∀ τ ∈ S, τ.1 ≤ σ.1) : IsTop S σ := by
  refine ⟨hσ, fun j φ hφ _ => hS σ hσ j φ hφ, fun τ hτ hne φ hφ he => hne ?_⟩
  obtain ⟨k, σ⟩ := σ
  obtain ⟨l, τ⟩ := τ
  have h1 := Fintype.card_le_of_injective φ hφ.injective
  have h2 : l ≤ k := hmax _ hτ
  simp only [Fintype.card_fin] at h1
  obtain rfl : k = l := by omega
  obtain rfl := eq_id_of_strictMono hφ
  exact congrArg (Sigma.mk k) ((face_id τ).symm.trans he)

open Classical in
/-- The other cells contain their faces. -/
theorem IsFaceClosed.erase {S : Finset (Cell X)} (hS : IsFaceClosed S) {σ : Cell X}
    (hσ : IsTop S σ) : IsFaceClosed (S.erase σ) := fun τ hτ j φ hφ => by
  refine Finset.mem_erase.2 ⟨fun he => ?_, hS τ (Finset.mem_of_mem_erase hτ) j φ hφ⟩
  subst he
  exact hσ.face_ne τ (Finset.mem_of_mem_erase hτ) (Finset.ne_of_mem_erase hτ) φ hφ rfl

/-- The map of the space of finitely many points to a path connected space is homotopic to a
constant map. -/
theorem homotopic_const_of_forall_eq_zero [PathConnectedSpace X] (x₀ : X) {S : Finset (Cell X)}
    (h : ∀ τ ∈ S, τ.1 = 0) : (evaluate S).Homotopic (ContinuousMap.const _ x₀) := by
  have hfin : (realize S).Finite := S.finite_toSet.biUnion fun τ hτ => by
    have : Subsingleton (stdSimplex ℝ (Fin (τ.1 + 1))) := by
      rw [h τ hτ]
      infer_instance
    exact finite_range _
  have : Finite (realize S) := hfin
  have : DiscreteTopology (realize S) := inferInstance
  let p : ∀ y : realize S, Path (evaluate S y) x₀ := fun y => PathConnectedSpace.somePath _ _
  refine ⟨⟨⟨fun q => p q.2 q.1, ?_⟩, fun y => (p y).source, fun y => (p y).target⟩⟩
  refine continuous_iff_continuousAt.2 fun ⟨s, y⟩ => ?_
  have h1 : ContinuousAt (fun q : unitInterval × realize S => p y q.1) (s, y) :=
    ((p y).continuous.comp continuous_fst).continuousAt
  refine h1.congr ?_
  filter_upwards [((isOpen_discrete {y}).preimage continuous_snd).mem_nhds
    (show (s, y).2 ∈ ({y} : Set (realize S)) from rfl)] with q hq
  rw [show q.2 = y from hq]

/-- **A map which factors through a complex of dimension three is bordant to a constant map**, also
for a complex of dimension four if it misses the barycentres of the cells of dimension four. -/
theorem exists_isBordantMap_const [PathConnectedSpace X] (x₀ : X) (S : Finset (Cell X))
    (hS : IsFaceClosed S) (hdim : ∀ τ ∈ S, τ.1 ≤ 4) (N : ClosedOrientedManifold 4)
    (g : C(N.carrier, realize S)) (hg : ∀ τ ∈ S, τ.1 = 4 → ∀ x,
      (g x : CoordSpace X) ≠ coord τ.2 stdSimplex.barycenter) :
    ∃ L : ClosedOrientedManifold 4,
      IsBordantMap ((evaluate S).comp g) (ContinuousMap.const L.carrier x₀) := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, S.card = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing S N with
  | _ n ih =>
    by_cases h0 : ∀ τ ∈ S, τ.1 = 0
    · exact ⟨N, IsBordantMap.of_homotopic ((homotopic_const_of_forall_eq_zero x₀ h0).comp
        (ContinuousMap.Homotopic.refl g))⟩
    push Not at h0
    obtain ⟨τ₀, hτ₀, hτ₀0⟩ := h0
    obtain ⟨σ, hσ, hmax⟩ := S.exists_max_image (fun τ => τ.1) ⟨τ₀, hτ₀⟩
    have hσ1 : 1 ≤ σ.1 := (Nat.one_le_iff_ne_zero.2 hτ₀0).trans (hmax τ₀ hτ₀)
    have hσ4 : σ.1 ≤ 4 := hdim σ hσ
    have hT := hS.isTop hσ hmax
    -- a bordant map which misses the barycentre of the cell
    obtain ⟨L, g₁, hg₁, hne, hg₁'⟩ :
        ∃ (L : ClosedOrientedManifold 4) (g₁ : C(L.carrier, realize S)), IsBordantMap g g₁ ∧
        (∀ x, (g₁ x : CoordSpace X) ≠ coord σ.2 stdSimplex.barycenter) ∧
        ∀ τ ∈ S, τ.1 = 4 → ∀ x, (g₁ x : CoordSpace X) ≠ coord τ.2 stdSimplex.barycenter := by
      by_cases h4 : σ.1 = 4
      · exact ⟨N, g, IsBordantMap.refl g, hg σ hσ h4, hg⟩
      obtain ⟨Φ, hΦ, hΦ0⟩ := hT.exists_isOpenEmbedding
      obtain ⟨L, g₁, h1, h2⟩ := exists_isBordantMap_forall_ne (q := 4 - σ.1) (m := 4) (by omega)
        (by omega) (by omega) N hΦ g
      exact ⟨L, g₁, h1, fun x hx => h2 x (Subtype.ext (hx.trans hΦ0.symm)), fun τ hτ hτ4 =>
        absurd (hmax τ hτ) (by omega)⟩
    obtain ⟨g₂, hg₂, hr, hb⟩ := hT.exists_homotopic_erase g₁ hne
    let g₃ : C(L.carrier, realize (S.erase σ)) :=
      ⟨fun x => ⟨g₂ x, hr x⟩, (continuous_subtype_val.comp g₂.continuous).subtype_mk _⟩
    obtain ⟨L', hL'⟩ := ih _ (hn ▸ Finset.card_erase_lt_of_mem hσ) (S.erase σ) (hS.erase hT)
      (fun τ hτ => hdim τ (Finset.mem_of_mem_erase hτ)) L g₃ (fun τ hτ hτ4 x hx => by
        have hτS := Finset.mem_of_mem_erase hτ
        rcases hb x with h | ⟨t, ht, h⟩
        · exact hg₁' τ hτS hτ4 x ((congrArg Subtype.val h).symm.trans hx)
        · have h1 : coord τ.2 stdSimplex.barycenter = coord σ.2 t := hx.symm.trans h
          obtain ⟨φ, hφ, he⟩ := exists_face_of_coord_ne_zero (h1 ▸ coord_self_ne_zero τ.2 fun i =>
            inv_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero))
          exact (hS.isTop hτS fun ρ hρ => (hdim ρ hρ).trans hτ4.ge).face_ne σ hσ
            (Finset.ne_of_mem_erase hτ).symm φ hφ he) rfl
    refine ⟨L', (hg₁.comp_left (evaluate S)).trans ((IsBordantMap.of_homotopic
      ((ContinuousMap.Homotopic.refl (evaluate S)).comp hg₂)).trans ?_)⟩
    convert hL' using 1
    ext x
    obtain ⟨τ, hτ, t, ht⟩ := mem_realize.1 (hr x)
    exact (evaluate_eq ht).trans (evaluate_eq (y := g₃ x) ht).symm

end FurtherTheorems.StableTheory
