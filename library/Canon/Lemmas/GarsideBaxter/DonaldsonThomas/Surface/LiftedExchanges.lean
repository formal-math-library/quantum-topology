/-
Exchanges of lifted triangulations followed on the surface.
-/
import Canon.Lemmas.FareySet.SignedAdjacency
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Surface.Corners
import Canon.Lemmas.QuantumTrace.Bridge.FaceFlipChain

/-!
# Exchanges of lifted triangulations without self-folded faces, on the surface

An ideal triangulation of a surface has no self-folded face exactly when its lift to a Farey set
has no corner between an edge and itself.  A chain of diagonal exchanges of lifted triangulations
without such corners is followed on the surface by straight diagonal exchanges of triangulations
without self-folded faces, with the lifts of all of them to the one universal cover.

## Main results

* `GarsideBaxter.DonaldsonThomas.forall_side_injective_iff`: no self-folded face, on the surface
  and on the Farey set.
* `GarsideBaxter.DonaldsonThomas.exists_reflTransGen_isProperExchange`: chains of exchanges are
  followed on the surface.
-/

open Filter Topology FareySet FareySet.IdealTriangulation

namespace GarsideBaxter.DonaldsonThomas

variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] {C : Type*} [CircularOrder C]
  {G : Type*} [Group G] [MulAction G C] [MulAction G X] [SimplyConnectedSpace X] {p : X → S}
  {cusp : C → Filter X} {ι : Type*} {n : ℕ}

/-- A triangulation of a surface has no self-folded face exactly when no corner of its lift lies
between an edge and itself. -/
theorem forall_side_injective_iff (T : FareySet.IdealTriangulation G p cusp ι)
    {side : Fin n → Fin 3 → ι} {π : C × C × C → Fin n × Fin 3}
    (hπ : IsCornerMap G T.label side π) :
    (∀ f, Function.Injective (side f)) ↔ ∀ i, T.cornerCount i i = 0 := by
  have := T.isFareyAction
  have h : LiesOver G T.label side := ⟨π, hπ.label_eq, hπ.rotate, hπ.surj, hπ.eq_iff⟩
  simp only [h.cornerCount_self_eq_zero_iff]
  refine ⟨fun hinj i f k hk hk' => ?_, fun hno f k l hkl => ?_⟩
  · have : k + 1 = k := hinj f (hk'.trans hk.symm)
    simp at this
  · by_contra hne
    have key : l = k + 1 ∨ k = l + 1 := by omega
    rcases key with rfl | rfl
    · exact hno _ f k rfl hkl.symm
    · exact hno _ f l rfl hkl

/-- **A chain of exchanges without self-folded faces, followed on the surface.**  If lifted
triangulations without corners between an edge and itself are joined by diagonal exchanges and
the first is the lift of the triangulation `μ` of the surface, then the last is the lift of a
triangulation joined to `μ` by straight exchanges of triangulations without self-folded faces. -/
theorem exists_reflTransGen_isProperExchange {M : Type*} [TopologicalSpace M] {P : Finset M}
    {p : X → ↥((P : Set M)ᶜ)} {U U' : FareySet.IdealTriangulation G p cusp ι}
    (hchain : Relation.ReflTransGen (fun A B : FareySet.IdealTriangulation G p cusp ι =>
      (∃ i, A.IsFlip B i) ∧ (∀ i, A.cornerCount i i = 0) ∧ ∀ i, B.cornerCount i i = 0) U U')
    {μ : Surface.IdealTriangulation ↥((P : Set M)ᶜ) (Fin n) ι}
    {π : C × C × C → Fin n × Fin 3}
    (hπ : IsCornerMap G U.label μ.side π) (hL : HasFaceLifts p cusp U.label μ π) :
    ∃ (μ' : Surface.IdealTriangulation ↥((P : Set M)ᶜ) (Fin n) ι)
      (π' : C × C × C → Fin n × Fin 3),
      IsCornerMap G U'.label μ'.side π' ∧ HasFaceLifts p cusp U'.label μ' π' ∧
        Relation.ReflTransGen IsProperExchange μ μ' := by
  induction hchain with
  | refl => exact ⟨μ, π, hπ, hL, Relation.ReflTransGen.refl⟩
  | @tail A B _ hlast ih =>
    obtain ⟨μ', π', hπ', hL', hc⟩ := ih
    obtain ⟨⟨i, hflip⟩, -, hB⟩ := hlast
    have := A.isFareyAction
    obtain ⟨a, b, c, d, h, hlab⟩ := hflip.exists_isFlippableSquare
    obtain ⟨hf, hd, -, hout, c1, c2, c3, c4⟩ :=
      h.corner_map_flipLabel μ' π' hπ'.label_eq hπ'.rotate hπ'.surj hπ'.eq_iff
    have hπ'' : IsCornerMap G B.label (μ'.diagonalExchange hf hd).side
        (flipCorner G π' a b c d) := by
      rw [hlab]
      exact ⟨c1, c2, c3, c4⟩
    refine ⟨_, _, hπ'', ?_, hc.tail ⟨_, _, _, _, hf, hd, rfl,
      (forall_side_injective_iff B hπ'').2 hB⟩⟩
    rw [hlab]
    exact h.lift_flipLabel μ' π' hπ'.eq_iff hf hd hout hL'

end GarsideBaxter.DonaldsonThomas
