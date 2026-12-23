import Canon.Lemmas.FurtherTheorems.IndexFour.Holonomy
import Canon.Subfactor.ADE.Proofs.ConnectionSubfactor

/-!
# The subfactor of two unitary matrices

Two unitary matrices of size two whose only common fixed matrices under conjugation are the scalars
give a subfactor of index `4` of a hyperfinite factor of type II₁. The numbers of closed walks at
the base of its principal graph are the dimensions of the common fixed vectors in the tensor powers
of the matrices of size two.

## Main results

* `FurtherTheorems.IndexFour.exists_subfactor_holonomy`: the subfactor.
-/

open CategoryTheory MonoidalCategory Matrix Subfactor

universe u

namespace FurtherTheorems.IndexFour

variable {K : StringGraph} (T : Transport K)

/-- The product of a connection with its conjugate, as an object of the category of connections. -/
noncomputable abbrev Transport.gen : ConnCat K :=
  T.conn.comp T.conn.dual

/-- The powers, as objects of the category of connections. -/
noncomputable abbrev Transport.powerObj (k : ℕ) : ConnCat K :=
  T.power k

/-- The powers in the category of connections. -/
theorem Transport.objPow_gen : ∀ k : ℕ, objPow T.gen k = T.powerObj k
  | 0 => rfl
  | k + 1 => by
    change (objPow T.gen k ⊗ T.gen) = _
    rw [Transport.objPow_gen k]
    rfl

/-- The maps into a power in the category of connections are the flat fields. -/
theorem Transport.finrank_unit_hom_objPow (hK : K.IsConnected) (k : ℕ) :
    Module.finrank ℂ (𝟙_ (ConnCat K) ⟶ objPow T.gen k) =
      Module.finrank ℂ (Connection.Flat (Connection.one K) (T.power k)) := by
  rw [T.objPow_gen k]
  exact (LinearEquiv.trans (Connection.flatEquivHom hK (Connection.one K) (T.power k))
    (LinearEquiv.ofBijective (Functor.mapLinearMap ℂ (ConnCat.toSect K)
        (X := 𝟙_ (ConnCat K)) (Y := T.powerObj k))
      ⟨(ConnCat.toSect K).map_injective, (ConnCat.toSect K).map_surjective⟩).symm).finrank_eq.symm

/-- **The subfactor of two unitary matrices.** -/
theorem exists_subfactor_holonomy {g h : Matrix (Fin 2) (Fin 2) ℂ} (hg : g * gᴴ = 1)
    (hh : h * hᴴ = 1) (h1 : Module.finrank ℂ (fixed g h 1) ≤ 1) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H),
      N ≤ M ∧ N.IsIIOneFactor ∧ M.IsIIOneFactor ∧ M.IsHyperfiniteB ∧
        VonNeumannAlgebra.jonesIndex N M = 4 ∧
        ∀ (V : Type) (Γ : PointedGraph V),
          IsPrincipalGraph (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) Γ → ∀ k, 1 ≤ k →
            Γ.walkCount (2 * k) Γ.base = Module.finrank ℂ (fixed g h k) := by
  set T := holonomy hg hh
  have : Nonempty {v // bipartite.start v} := ⟨⟨(true, 0), rfl⟩⟩
  obtain ⟨S⟩ := T.conn.nonempty_sectorModel isConnected_bipartite
    (show (1 : ℝ) < 3 by norm_num)
  have hfin : ∀ c c' : ConnCat bipartite, Module.Finite ℂ (c ⟶ c') := fun c c' =>
    Connection.finite_hom isConnected_bipartite c c'
  have hcount : ∀ k, Module.finrank ℂ (𝟙_ (ConnCat bipartite) ⟶ objPow T.gen k) =
      Module.finrank ℂ (fixed g h k) := fun k =>
    (T.finrank_unit_hom_objPow isConnected_bipartite k).trans (finrank_flat_holonomy hg hh k)
  have ha : Module.finrank ℂ (𝟙_ (ConnCat bipartite) ⟶ T.gen) ≤ 1 := by
    refine le_trans (le_of_eq ?_) ((hcount 1).trans_le h1)
    exact (Linear.homCongr ℂ (Iso.refl _) (λ_ T.gen).symm).finrank_eq
  let _ : MonObj T.gen := T.conn.monObj
  obtain ⟨H, _, _, _, N, M, hNM, hN, hM, hyp, hidx, Φ, _, _, _, _, _, ⟨e⟩⟩ :=
    SectorModel.exists_subfactor.{u} S hfin ha
  have h4 : VonNeumannAlgebra.jonesIndex N M = 4 := by
    rw [hidx]
    change ENNReal.ofReal (2 * 2) = 4
    norm_num
  refine ⟨H, _, _, _, N, M, hNM, hN, hM, hyp, h4, fun V Γ hΓ k hk => ?_⟩
  rw [← finrank_unit_hom_pow_eq_walkCount hN hM hNM (by rw [h4]; exact ENNReal.ofNat_ne_top) hΓ hk,
    finrank_unit_hom_objPow_map Φ e k, hcount]

end FurtherTheorems.IndexFour
