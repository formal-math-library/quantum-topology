import Canon.Lemmas.StatementNotions.WFoam.CompatibleEven
import Canon.Lemmas.StatementNotions.WFoam.WiringPowers

/-!
# The theorem on compatible expansions, proved

A compatible expansion solves the associator equation and is normalised by the noose; a
normalised solution of both equations gives a compatible expansion, as the two families of
values agree on the generators of the knotted graphs.
-/

namespace FurtherProofs

open WFoamB

/-- **Expansions of orientable w-tangled foams compatible with an expansion of knotted
trivalent graphs** (Bar-Natan–Dancso, Theorem 4.27).

Route: that of the source. Its Lemma 4.28 is `WFoamB.StrandWords.IsTanAutSeries.eq_iff`, and the
bijection of Theorem 4.23 is `WFoamB.exists_equiv_isSolution`. The facts taken from Alekseev and
Torossian (their Theorem 7.5 and Propositions 9.2, 9.3) enter as
`WFoamB.exists_normalised_isSolution`, which gives existence. The values at the generators of
knotted graphs give the equations, with the noose giving the normalisation
(`WFoamB.IsCompatible.component_one_eq_zero`); conversely agreement at the generators is enough
(`WFoamB.SKTG.isCompatible_of_isSolution`). Departures from the text, without which it fails as we read it:
`F` is normalised in degree one (`WFoamB.not_forall_isCompatible_iff_twist_associator`), and
expansions need not commute with the wenjugation of caps
(`StatementNotions.WFoam.exists_associator_without_compatible_expansion`).
First proved or stated (we believe): Alekseev, Torossian (2008), The Kashiwara–Vergne conjecture and Drinfeld's associators [algebraic form]; Bar-Natan, Dancso (2014), Finite type invariants of w-knotted objects II [w-foam form]; Bar-Natan, Dancso (2023), Corrigendum to "Finite type invariants of w-knotted objects II" [form for orientable foams with wenjugation]. -/
theorem exists_compatible_expansion_normalised {K : Type*} [Field K] [CharZero K]
    (Zu : ∀ α : sKTGSig.1, sKTG.Obj α → (Au K).Obj α)
    (hZu : IsHomomorphicExpansionU K Zu) (Φ : KV.Ass K (Fin 3))
    (hA : IsHorizontalChordAssociator Φ)
    (hΦ : IsHorizontalSeries K (Zu (Sigma.fst (α := sKTGSig.1) (β := sKTG.Obj) sKTG.rightAssociator)
      (Sigma.snd (α := sKTGSig.1) (β := sKTG.Obj) sKTG.rightAssociator)) Φ)
    (hn : IsNooseValue K Zu) :
    (∃ Zw : ∀ α : oSkeletonSig.1, wTFo.Obj α → ∀ m, ArrowSpace K true α m,
        IsHomomorphicExpansionWith K capFreeWenjugationPositiveDiscOperations Zw ∧
          (∀ α x, ArrowSpace.IsGroupLike K true (Zw α x)) ∧ ArrowSpace.IsVSmall K true Zw ∧
            IsSquareCompatible K Zu Zw) ∧
      ∃ e : {Z : ∀ α : oSkeletonSig.1, wTFo.Obj α → ∀ m, ArrowSpace K true α m //
            IsHomomorphicExpansionWith K capFreeWenjugationPositiveDiscOperations Z ∧
              (∀ α x, ArrowSpace.IsGroupLike K true (Z α x)) ∧ ArrowSpace.IsVSmall K true Z} ≃
          {u : KV.tder K 2 // KV.IsSolution u},
        (∀ Z, ∃ V : GradedCompletion (ArrowAlgebra.degreePart K 2),
          ArrowSpace.IsVertexValue K true Z.1 V ∧ IsVertexTangentialAut V (e Z).1) ∧
          ∀ Z, IsSquareCompatible K Zu Z.1 ↔
            IsTwistSolution (e Z).1 ∧ IsAssociatorSolution Φ (e Z).1 ∧
              GradedCompletion.component (FreeAlgebra.gradedPart K (Fin 2)) 1
                (((e Z).1 : Fin 2 → KV.Ass K (Fin 2)) 1) = 0 := by
  obtain ⟨-, e, he, -, hiff⟩ := exists_equiv_compatible (Zu := Zu) hA hΦ
    (fun hc hZ hg _ _ hV _ hu hVu => hc.component_one_eq_zero hn hZ hg hV hu hVu)
    (fun hZ hg _ _ hV _ hu hVu htw hass h1 =>
      SKTG.isCompatible_of_isSolution hZu hA hΦ hn hZ hg hV hu hVu htw hass h1)
  let g := Equiv.subtypeEquivRight fun Z : ∀ α : oSkeletonSig.1, wTFo.Obj α → ∀ m,
    ArrowSpace K true α m => and_congr_left' (c := (∀ α x, ArrowSpace.IsGroupLike K true (Z α x)) ∧
      ArrowSpace.IsVSmall K true Z) (isHomomorphicExpansionWith_iff_on wiring_mem_capFree Z)
  have hg := fun Z => StatementNotions.WFoam.isSquareCompatible_iff_isCompatible.trans (hiff (g Z))
  refine ⟨?_, g.trans e, fun Z => he (g Z), hg⟩
  obtain ⟨u, hu, h⟩ := exists_normalised_isSolution hA
  obtain ⟨Z, hZ⟩ := (g.trans e).surjective ⟨u, hu⟩
  exact ⟨Z.1, Z.2.1, Z.2.2.1, Z.2.2.2, (hg Z).2 (by rwa [← Equiv.trans_apply, hZ])⟩

end FurtherProofs
