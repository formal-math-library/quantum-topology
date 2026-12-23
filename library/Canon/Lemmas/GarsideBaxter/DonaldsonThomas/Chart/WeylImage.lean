/-
The images of a framed local system under permutations at the punctures.
-/
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Chart.CornerSystems
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Chart.InvariantFlag

/-!
# Weyl images from the monodromies at the corners

On a fixed local system a framing is a family of flags at the corners of the faces that the
crossings of the glued sides carry to one another.  If at every corner of a puncture a monodromy
about it is regular at the flag, then every permutation at the punctures has an image.

## Main definitions and statements

* `GarsideBaxter.DonaldsonThomas.glueCrossing T L`: the crossing of a side to its mate.
* `GarsideBaxter.DonaldsonThomas.IsRegularFamily`: monodromies at the corners, regular at the
  punctures.
* `GarsideBaxter.DonaldsonThomas.exists_isWeylImage`: existence.
-/

open Surface FockGoncharov Filter Topology
open scoped MatrixGroups

noncomputable section

namespace GarsideBaxter.DonaldsonThomas

universe u v

variable {K : Type v} [Field K] {m : ℕ} {M : Type u} [TopologicalSpace M] {P : Finset M}
  {F E : Type*} {T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E}
  {L L' : FramedLocalSystem K m P}

variable (T L) in
/-- The transport from the centre of a face through a side to the centre of the glued face. -/
def glueCrossing (q : F × Fin 3) : PGL(m, K) :=
  open Classical in if h : ∃ q', T.IsMate q q' then centreCrossing T L q h.choose else 1

/-- The crossing over a side with a given mate. -/
theorem glueCrossing_eq {q q' : F × Fin 3} (h : T.IsMate q q') :
    glueCrossing T L q = centreCrossing T L q q' := by
  have hex : ∃ q', T.IsMate q q' := ⟨q', h⟩
  rw [glueCrossing, dif_pos hex, h.unique hex.choose_spec]

/-- The crossings depend on the local system alone. -/
theorem glueCrossing_congr (h : L'.localSystem = L.localSystem) :
    glueCrossing T L' = glueCrossing T L := by
  funext q
  by_cases hq : ∃ q', T.IsMate q q'
  · obtain ⟨q', hq⟩ := hq
    rw [glueCrossing_eq hq, glueCrossing_eq hq, centreCrossing, centreCrossing, h]
  · rw [glueCrossing, glueCrossing, dif_neg hq, dif_neg hq]

/-- The corner flags of a system are glued by its crossings. -/
theorem isGluedFlags_cornerFlags [T2Space M] {G : F → Fin 3 → Flag K m}
    (hG : ∀ f i, IsCornerFlag T L f i triangleCentre (G f i)) :
    IsGluedFlags T (glueCrossing T L) G := fun h => by
  rw [glueCrossing_eq h]
  exact ⟨centreCrossing_smul hG h, centreCrossing_smul_add_one hG h⟩

/-- The corner flags of any framing of the local system of `L` are glued by the crossings of
`L`. -/
theorem isGluedFlags_of_localSystem_eq [T2Space M] {G : F → Fin 3 → Flag K m}
    (h : L'.localSystem = L.localSystem)
    (hG : ∀ f i, IsCornerFlag T L' f i triangleCentre (G f i)) :
    IsGluedFlags T (glueCrossing T L) G := fun {_ _ _ _} hq => by
  rw [← glueCrossing_congr h]
  exact isGluedFlags_cornerFlags hG hq

variable (T L) in
/-- A family of monodromies at the corners: they fix all glued flags and the crossings conjugate
them into one another. -/
structure IsCornerMonodromy (A : F → Fin 3 → PGL(m, K)) : Prop where
  /-- A monodromy fixes the flag at its corner of every framing. -/
  smul_eq : ∀ G, IsGluedFlags T (glueCrossing T L) G → ∀ f i, A f i • G f i = G f i
  /-- The monodromy at the next corner round a marked point. -/
  conj : ∀ {f g : F} {k l : Fin 3}, T.IsMate (f, k) (g, l) →
    A g (l + 1) = glueCrossing T L (f, k) * A f k * (glueCrossing T L (f, k))⁻¹

variable [CompactSpace M] [T2Space M]

variable (T L) in
/-- A family of monodromies is regular at the flags of all corners of punctures. -/
def IsRegularFamily (A : F → Fin 3 → PGL(m, K)) (G : F → Fin 3 → Flag K m) : Prop :=
  IsCornerMonodromy T L A ∧ ∀ f i,
    (cornerPoint T (f, i) : M) ∉ TopManifold.boundary 2 M → IsRegularAt (A f i) (G f i)

variable {A : F → Fin 3 → PGL(m, K)} {G G₁ G₂ : F → Fin 3 → Flag K m}
  {L₁ L₂ : FramedLocalSystem K m P} {w : P → Equiv.Perm (Fin m)}

/-- **Weyl images exist** where the monodromies at the punctures are regular. -/
theorem exists_isWeylImage (hA : IsRegularFamily T L A G)
    (hG : ∀ f i, IsCornerFlag T L f i triangleCentre (G f i)) (w : P → Equiv.Perm (Fin m)) :
    ∃ L', IsWeylImage w L L' := by
  classical
  let G' : F → Fin 3 → Flag K m := fun f i =>
    if hb : (cornerPoint T (f, i) : M) ∈ TopManifold.boundary 2 M then G f i
    else (existsUnique_fixed_relativePosition (hA.2 f i hb) (w (cornerPoint T (f, i)))).choose
  have hpos : ∀ f i, (cornerPoint T (f, i) : M) ∉ TopManifold.boundary 2 M →
      A f i • G' f i = G' f i ∧
        HasRelativePosition (G f i) (G' f i) (w (cornerPoint T (f, i))) := fun f i hb => by
    simp only [G', dif_neg hb]
    exact (existsUnique_fixed_relativePosition (hA.2 f i hb) _).choose_spec.1
  have step : ∀ f g k l, T.IsMate (f, k) (g, l) →
      centreCrossing T L (f, k) (g, l) • G' f k = G' g (l + 1) := fun f g k l hq => by
    have e := (cornerPoint_eq_of_isMate hq).1
    have hc := centreCrossing_smul hG hq
    by_cases hb : (cornerPoint T (f, k) : M) ∈ TopManifold.boundary 2 M
    · simpa [G', hb, e ▸ hb] using hc
    · obtain ⟨h1, h2⟩ := hpos f k hb
      refine (existsUnique_fixed_relativePosition (hA.2 g (l + 1) (e ▸ hb))
        (w (cornerPoint T (g, l + 1)))).unique ⟨?_, ?_⟩ (hpos g (l + 1) (e ▸ hb))
      · rw [hA.1.conj hq, glueCrossing_eq hq, mul_smul, mul_smul, inv_smul_smul, h1]
      · rw [← hc, ← e]
        exact h2.smul _
  obtain ⟨L', hls, hG'⟩ := exists_system_with_flags L step
  exact ⟨L', (isWeylImage_iff w hG hG').2
    ⟨hls, fun f i => ⟨fun hb => by simp only [G', dif_pos hb], fun hb => (hpos f i hb).2⟩⟩⟩

end GarsideBaxter.DonaldsonThomas
