/-
Existence of a holonomy system of the connection of a Wirtinger–KZ family on the complement of
a string link.
-/
import Canon.Lemmas.Kontsevich.Milnor.ChartAtlas
import Canon.Lemmas.Kontsevich.Milnor.ChartBridge
import Canon.Lemmas.Kontsevich.Milnor.ChartSystem
import Canon.Lemmas.Kontsevich.Milnor.ChartTransport

/-!
# Existence of holonomy systems

Let the string picture `M` present the string link `T`, and let `Θ` solve the Wirtinger–KZ
system of `M`.  The charts of the connection of `Θ` around the points of the complement of `T`
(`StringPicture.IsMorseLike.exists_isChart`) form a system of local primitives with values in
the units of the completed free algebra (`exists_localPrimitives`), and this system is a
holonomy system of `Θ` (`StringPicture.isHolonomy_of_isChart`): `exists_isHolonomy`.
-/

open Set

noncomputable section

namespace Kontsevich

namespace Milnor

variable {m : ℕ} {M : StringPicture m} {Θ : Fin M.c → ℝ → List (Fin m) → ℂ} {T : TangleB m 0}
  {p : Fin m → ℝ}

/-- **Existence of a holonomy system.**  For a string picture `M` that presents the string link
`T` and has the properties of the picture of a Morse string link, every solution `Θ` of the
Wirtinger–KZ system of `M` has a holonomy system on the complement of `T`: a system of local
primitives of the connection of `Θ`, with values in the units of the completed free algebra,
whose holonomy along the segments in the two faces and along the front edge is given by the
transports of the planar connections and of the connection on the front line. -/
theorem exists_isHolonomy (hMT : M.Presents T)
    (hML : M.IsMorseLike T.height (fun i => ((p i : ℝ) : ℂ))) (hΘ : M.IsWirtingerKZ Θ) :
    ∃ (ι : Type) (c : Topology.LocalPrimitives ι ↥T.complement
      (GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin m)))ˣ), M.IsHolonomy T p Θ c := by
  obtain ⟨c, hc⟩ := exists_localPrimitives (M := M) (Θ := Θ) (T := T) (p := p) hΘ fun q =>
    hML.exists_isChart hΘ T.height_pos q.2.1.2.2 (hMT.planeLevel_notMem_closure_curve q.2)
  refine ⟨_, c, StringPicture.isHolonomy_of_isChart c fun a => ?_⟩
  obtain ⟨G, r, -, hG, hU, hg⟩ := hc a
  exact ⟨G, _, _, Metric.isOpen_ball, hG, hU, hg⟩

end Milnor

end Kontsevich

end
