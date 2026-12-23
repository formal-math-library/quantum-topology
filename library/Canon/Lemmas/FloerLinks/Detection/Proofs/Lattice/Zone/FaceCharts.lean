/-
Lemmas only: charts in which a spreading property is uniform on the faces of a sector.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.FacesAtPoint
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Zone.FaceBoxSides

/-!
# Charts on the faces of a placed sheet

Near any point the faces of one sector that contain it agree on a property that spreads over the
faces: at points of one side of the zeros it is the same on all faces of one sign, a zero with a
good point on the side from which the sheet is pushed makes all good, and where the signs differ
all are good.

## Main definitions

* `FloerLinks.Lattice.IsFaceChart`

## Main results

* `FloerLinks.Lattice.exists_faceChart`
-/

noncomputable section

open Set Filter Topology Grid.Cubical Canon.Sutured
open Canon (SphereThree)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

/-- A map on cubes agrees with itself at two points in the sense of the sides of its zeros: if
both values are near one, their imaginary parts have one sign. -/
def OnOneSide (w w' : ℂ) : Prop :=
  15 / 16 < w.re → 15 / 16 < w'.re → 0 < w.im * w'.im

/-- In the neighbourhood the faces of one sector at the point agree on the property. -/
structure IsFaceChart (L : Layout) (c₀ : Vertex) (G : Vertex → ℝ × ℝ × ℝ → ℂ)
    (Q : Square → Bool → Set (ℝ × ℝ × ℝ)) (p : ℝ × ℝ × ℝ) (U : Set (ℝ × ℝ × ℝ)) : Prop where
  /-- On one side it is the same. -/
  same : ∀ (s t : L.squares) us ut, L.IsFaceOf c₀ s us → L.IsFaceOf c₀ t ut →
    InSector L.sheets ((s : Square).cubeOn us) ((t : Square).cubeOn ut) →
    p ∈ (s : Square).carrier → p ∈ (t : Square).carrier →
    L.sideFactor s us = L.sideFactor t ut →
      ∀ z ∈ U ∩ (s : Square).carrier, ∀ z' ∈ U ∩ (t : Square).carrier,
        G ((s : Square).cubeOn us) z ≠ 1 → G ((t : Square).cubeOn ut) z' ≠ 1 →
        OnOneSide (G ((s : Square).cubeOn us) z) (G ((t : Square).cubeOn ut) z') →
          (z ∈ Q s us ↔ z' ∈ Q t ut)
  /-- A zero with a good point on the side of the push makes all good. -/
  cross : ∀ (s t : L.squares) us ut, L.IsFaceOf c₀ s us → L.IsFaceOf c₀ t ut →
    InSector L.sheets ((s : Square).cubeOn us) ((t : Square).cubeOn ut) →
    p ∈ (s : Square).carrier → p ∈ (t : Square).carrier →
    L.sideFactor s us = L.sideFactor t ut →
      ∀ z ∈ U ∩ (s : Square).carrier, G ((s : Square).cubeOn us) z = 1 →
      ∀ z' ∈ U ∩ (s : Square).carrier,
        L.sideFactor s us * (G ((s : Square).cubeOn us) z').im < 0 → z' ∈ Q s us →
          U ∩ (t : Square).carrier ⊆ Q t ut
  /-- Where two signs meet all are good. -/
  mixed : ∀ (s t : L.squares) us ut, L.IsFaceOf c₀ s us → L.IsFaceOf c₀ t ut →
    InSector L.sheets ((s : Square).cubeOn us) ((t : Square).cubeOn ut) →
    p ∈ (s : Square).carrier → p ∈ (t : Square).carrier →
    L.sideFactor s us ≠ L.sideFactor t ut → U ∩ (s : Square).carrier ⊆ Q s us

variable {P : Piece SphereThree} {φ : SphereThree → ℂ} {κ : ℝ} {N : ℕ} {L : Layout}
  {c₀ : Vertex} {e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree} {g : Space → ℂ}
  {G : Vertex → ℝ × ℝ × ℝ → ℂ} {Q : Square → Bool → Set (ℝ × ℝ × ℝ)}

/-- **Cubes of one sector share their extensions.** -/
theorem cubeExtension_eq_of_inSector (hN : 0 < N) (hac : ∀ u, IsAcuteAt L.sheets u)
    (h : IsPlacedSheet N κ L c₀ P φ e g)
    (hG : ∀ C, SameRegion L.sheets c₀ C → IsCubeExtension N g C (G C)) {C C' : Vertex}
    (hC : SameRegion L.sheets c₀ C) (hC' : SameRegion L.sheets c₀ C')
    (hsec : InSector L.sheets C C') {y : ℝ × ℝ × ℝ} (hy : y ∈ closedCube C)
    (hy' : y ∈ closedCube C') : G C y = G C' y := by
  obtain ⟨v, o, o', eo, eo', hs⟩ := hsec
  obtain ⟨Gs, hGs, he, -⟩ := h.sector v o (by rw [eo]; exact hC)
  have hsame : ∀ o'', SameSector L.sheets v o o'' ↔ SameSector L.sheets v o' o'' := fun o'' =>
    ⟨fun h' => hs.symm.trans h', fun h' => hs.trans h'⟩
  have hbox : sectorBox N L.sheets v o' = sectorBox N L.sheets v o := by
    simp only [sectorBox, hsame]
  have he' : EqOn Gs g (sectorBox N L.sheets v o' ∩ openRegion N L.sheets c₀) := hbox.symm ▸ he
  rw [((hG C hC).eq_sector hN hac eo hC hGs he hy).1,
    ((hG C' hC').eq_sector hN hac eo' hC' hGs he' hy').1]

/-- Values on an edge of one sign are equal. -/
theorem Layout.edgeValue_eq_of_ne_neg {s t : L.squares} {u w : Vertex}
    (hs : L.edgeValue s u w ≠ 0) (ht : L.edgeValue t u w ≠ 0)
    (h : L.edgeValue t u w ≠ -L.edgeValue s u w) : L.edgeValue t u w = L.edgeValue s u w := by
  rcases Detection.edgeSign_eq_one_or (show Detection.edgeSign _ _ s u w ≠ 0 from hs) with a | a <;>
    rcases Detection.edgeSign_eq_one_or (show Detection.edgeSign _ _ t u w ≠ 0 from ht) with
      b | b <;>
    simp only [Layout.edgeValue] at h ⊢ <;> omega

variable (hN : 0 < N) (hac : ∀ u, IsAcuteAt L.sheets u) (h : IsPlacedSheet N κ L c₀ P φ e g)
  (hG : ∀ C, SameRegion L.sheets c₀ C → IsCubeExtension N g C (G C))
  (hQ : L.SpreadsOverFaces c₀ G Q)

include hN hac h hG hQ in
/-- Where no zero is, faces of one sector agree at the point. -/
theorem mem_iff_of_ne_one {p : ℝ × ℝ × ℝ} {s t : L.squares} {us ut : Bool}
    (hs : L.IsFaceOf c₀ s us) (ht : L.IsFaceOf c₀ t ut)
    (hsec : InSector L.sheets ((s : Square).cubeOn us) ((t : Square).cubeOn ut))
    (hps : p ∈ (s : Square).carrier) (hpt : p ∈ (t : Square).carrier)
    (hne : G ((s : Square).cubeOn us) p ≠ 1) :
    (p ∈ Q s us ↔ p ∈ Q t ut) ∧ (L.sideFactor s us ≠ L.sideFactor t ut → p ∈ Q s us) := by
  have hcube : ∀ {x : Square} (up : Bool), p ∈ x.carrier → p ∈ closedCube (x.cubeOn up) :=
    fun up hx => mem_closedCube_of_mem_carrier hx up
  have hclose : ∀ q, |pointCoord q p - normalCoord q (cubeAt p)| < 1 := fun q => by
    have ev : normalCoord q (cubeAt p) = ⌊pointCoord q p⌋ := by cases q <;> rfl
    rw [ev, abs_lt]
    constructor <;> linarith [Int.floor_le (pointCoord q p), Int.lt_floor_add_one (pointCoord q p)]
  -- at the point being in one sector is an equivalence
  have hat : ∀ {x : Square} (up : Bool), p ∈ x.carrier →
      ∃ o, x.cubeOn up = octantCube (cubeAt p) o := fun {x} up hx => by
    obtain ⟨o, h₁, k₁⟩ := exists_octantFace_of_close hx hclose up
    exact ⟨o, cubeOn_eq_octantCube h₁ k₁⟩
  have htrans : ∀ {x y z : Square} {ux uy uz : Bool}, p ∈ x.carrier → p ∈ y.carrier →
      p ∈ z.carrier → InSector L.sheets (x.cubeOn ux) (y.cubeOn uy) →
      InSector L.sheets (y.cubeOn uy) (z.cubeOn uz) →
        InSector L.sheets (x.cubeOn ux) (z.cubeOn uz) := fun {x y z ux uy uz} hx hy hz hxy hyz => by
    obtain ⟨o₁, e₁⟩ := hat ux hx
    obtain ⟨o₂, e₂⟩ := hat uy hy
    obtain ⟨o₃, e₃⟩ := hat uz hz
    rw [e₁, e₂, inSector_iff hac] at hxy
    rw [e₂, e₃, inSector_iff hac] at hyz
    rw [e₁, e₃, inSector_iff hac]
    exact hxy.trans hyz
  have hsymm : ∀ {c c' : Vertex}, InSector L.sheets c c' → InSector L.sheets c' c :=
    fun ⟨v, o, o', e, e', hs⟩ => ⟨v, o', o, e', e, hs.symm⟩
  have hrefl : InSector L.sheets ((s : Square).cubeOn us) ((s : Square).cubeOn us) := by
    obtain ⟨o, eo⟩ := hat us hps
    exact ⟨_, o, o, eo.symm, eo.symm, .refl⟩
  -- the value is the same on the faces of the sector
  have key := Layout.iff_of_inSector (c₀ := c₀) hac (y := p)
    (S := fun x up => InSector L.sheets ((s : Square).cubeOn us) ((x : Square).cubeOn up) →
      p ∈ Q x up)
    (fun a b ua ub u w ha hb hab hpa hpb hsab hu hw hiff => ?_) hs ht hsec hps hpt
  · exact ⟨⟨fun hp => key.1.1 (fun _ => hp) hsec, fun hp => key.1.2 (fun _ => hp) hrefl⟩,
      fun hd => key.2 hd hrefl⟩
  have hcubes : InSector L.sheets ((s : Square).cubeOn us) ((a : Square).cubeOn ua) →
      InSector L.sheets ((s : Square).cubeOn us) ((b : Square).cubeOn ub) := fun hsa =>
    htrans hps hpa hpb hsa hsab
  have hba : InSector L.sheets ((s : Square).cubeOn us) ((b : Square).cubeOn ub) →
      InSector L.sheets ((s : Square).cubeOn us) ((a : Square).cubeOn ua) := fun hsb =>
    htrans hps hpb hpa hsb (hsymm hsab)
  have hneAt : ∀ (x : Square) (up : Bool), p ∈ x.carrier → L.IsFaceOf c₀ x up →
      InSector L.sheets ((s : Square).cubeOn us) (x.cubeOn up) →
        G (x.cubeOn up) p ≠ 1 := fun x up hx hf hsx => by
    rwa [← cubeExtension_eq_of_inSector hN hac h hG hs.2 hf.2 hsx (hcube us hps) (hcube up hx)]
  have spread : ∀ (x : Square) (up : Bool), p ∈ x.carrier → L.IsFaceOf c₀ x up →
      InSector L.sheets ((s : Square).cubeOn us) (x.cubeOn up) →
        p ∈ Q x up → ∀ᶠ z in 𝓝[x.carrier] p, z ∈ Q x up := fun x up hx hf hsx hQx =>
    (hQ.off x up hf p hx (hneAt x up hx hf hsx)).mono fun z hz => hz.2 hQx
  by_cases hfac : L.sideFactor a ua = L.sideFactor b ub
  · have hopp := hiff.1 hfac
    refine ⟨⟨fun hSa hsb => ?_, fun hSb hsa => ?_⟩, fun hd => absurd hfac hd⟩
    · exact (hQ.glue a b ua ub u w ha hb hu hopp p ⟨hpa, hpb⟩
        (spread a ua hpa ha (hba hsb) (hSa (hba hsb)))).self_of_nhdsWithin hpb
    · exact (hQ.glue b a ub ua u w hb ha hw (by rw [hopp, neg_neg]) p ⟨hpb, hpa⟩
        (spread b ub hpb hb (hcubes hsa) (hSb (hcubes hsa)))).self_of_nhdsWithin hpa
  · have heq := Layout.edgeValue_eq_of_ne_neg hu hw fun e => hfac (hiff.2 e)
    have hA : p ∈ Q a ua :=
      (hQ.suture a b ua ub u w ha hb hab hu heq p ⟨hpa, hpb⟩).self_of_nhdsWithin hpa
    have hB : p ∈ Q b ub :=
      (hQ.suture b a ub ua u w hb ha hab.symm hw heq.symm p ⟨hpb, hpa⟩).self_of_nhdsWithin hpb
    exact ⟨iff_of_true (fun _ => hA) (fun _ => hB), fun _ _ => hA⟩

include hN hac h hG hQ in
/-- **Charts exist.** -/
theorem exists_faceChart (p : ℝ × ℝ × ℝ) : ∃ U ∈ 𝓝 p, IsFaceChart L c₀ G Q p U := by
  classical
  suffices key : ∀ (s t : L.squares) us ut, L.IsFaceOf c₀ s us → L.IsFaceOf c₀ t ut →
      InSector L.sheets ((s : Square).cubeOn us) ((t : Square).cubeOn ut) →
      p ∈ (s : Square).carrier → p ∈ (t : Square).carrier → ∃ U ∈ 𝓝 p,
        (L.sideFactor s us = L.sideFactor t ut →
          (∀ z ∈ U ∩ (s : Square).carrier, ∀ z' ∈ U ∩ (t : Square).carrier,
            G ((s : Square).cubeOn us) z ≠ 1 → G ((t : Square).cubeOn ut) z' ≠ 1 →
            OnOneSide (G ((s : Square).cubeOn us) z) (G ((t : Square).cubeOn ut) z') →
              (z ∈ Q s us ↔ z' ∈ Q t ut)) ∧
          ∀ z ∈ U ∩ (s : Square).carrier, G ((s : Square).cubeOn us) z = 1 →
            ∀ z' ∈ U ∩ (s : Square).carrier,
              L.sideFactor s us * (G ((s : Square).cubeOn us) z').im < 0 → z' ∈ Q s us →
                U ∩ (t : Square).carrier ⊆ Q t ut) ∧
        (L.sideFactor s us ≠ L.sideFactor t ut → U ∩ (s : Square).carrier ⊆ Q s us) by
    choose U hU using key
    let F : (L.squares × Bool) × (L.squares × Bool) → Set (ℝ × ℝ × ℝ) := fun x =>
      if hx : L.IsFaceOf c₀ x.1.1 x.1.2 ∧ L.IsFaceOf c₀ x.2.1 x.2.2 ∧
          InSector L.sheets ((x.1.1 : Square).cubeOn x.1.2) ((x.2.1 : Square).cubeOn x.2.2) ∧
          p ∈ (x.1.1 : Square).carrier ∧ p ∈ (x.2.1 : Square).carrier then
        U x.1.1 x.2.1 x.1.2 x.2.2 hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2
      else univ
    have hF : ∀ x, F x ∈ 𝓝 p := fun x => by
      simp only [F]
      split_ifs with hx
      · exact (hU _ _ _ _ _ _ _ _ _).1
      · exact univ_mem
    have hsub : ∀ {s t : L.squares} {us ut} (hs : L.IsFaceOf c₀ s us) (ht : L.IsFaceOf c₀ t ut)
        (hsec : InSector L.sheets ((s : Square).cubeOn us) ((t : Square).cubeOn ut))
        (hps : p ∈ (s : Square).carrier) (hpt : p ∈ (t : Square).carrier),
        ⋂ x, F x ⊆ U s t us ut hs ht hsec hps hpt := fun {s t us ut} hs ht hsec hps hpt =>
      (iInter_subset F ((s, us), (t, ut))).trans_eq (by simp [F, hs, ht, hsec, hps, hpt])
    refine ⟨⋂ x, F x, iInter_mem.2 hF, ?_, ?_, ?_⟩
    · intro s t us ut hs ht hsec hps hpt hf z hz z' hz'
      exact ((hU s t us ut hs ht hsec hps hpt).2.1 hf).1 z ⟨hsub hs ht hsec hps hpt hz.1, hz.2⟩ z'
        ⟨hsub hs ht hsec hps hpt hz'.1, hz'.2⟩
    · intro s t us ut hs ht hsec hps hpt hf z hz h1 z' hz' hm hQ' x hx
      exact ((hU s t us ut hs ht hsec hps hpt).2.1 hf).2 z ⟨hsub hs ht hsec hps hpt hz.1, hz.2⟩ h1
        z' ⟨hsub hs ht hsec hps hpt hz'.1, hz'.2⟩ hm hQ' ⟨hsub hs ht hsec hps hpt hx.1, hx.2⟩
    · intro s t us ut hs ht hsec hps hpt hf x hx
      exact (hU s t us ut hs ht hsec hps hpt).2.2 hf ⟨hsub hs ht hsec hps hpt hx.1, hx.2⟩
  intro s t us ut hs ht hsec hps hpt
  have heq : ∀ z, z ∈ (s : Square).carrier → z ∈ (t : Square).carrier →
      G ((t : Square).cubeOn ut) z = G ((s : Square).cubeOn us) z := fun z hzs hzt =>
    (cubeExtension_eq_of_inSector hN hac h hG hs.2 ht.2 hsec (mem_closedCube_of_mem_carrier hzs us)
      (mem_closedCube_of_mem_carrier hzt ut)).symm
  by_cases h1 : G ((s : Square).cubeOn us) p = 1
  swap
  · -- no zero
    obtain ⟨hiff, hdiff⟩ := mem_iff_of_ne_one hN hac h hG hQ hs ht hsec hps hpt h1
    obtain ⟨U, hU, hUs⟩ := (eventually_nhdsWithin_iff.1 (hQ.off s us hs p hps h1)).exists_mem
    obtain ⟨V, hV, hVt⟩ := (eventually_nhdsWithin_iff.1
      (hQ.off t ut ht p hpt (by rwa [heq p hps hpt]))).exists_mem
    have hW : ∀ᶠ z in 𝓝 p, G ((s : Square).cubeOn us) z ≠ 1 :=
      (hG _ hs.2).contDiff.continuous.continuousAt.eventually_ne h1
    obtain ⟨W, hW, hWs⟩ := hW.exists_mem
    refine ⟨U ∩ V ∩ W, inter_mem (inter_mem hU hV) hW, fun hf => ⟨?_, ?_⟩, fun hd z hz => ?_⟩
    · intro z hz z' hz' _ _ _
      rw [hUs z hz.1.1.1 hz.2, hVt z' hz'.1.1.2 hz'.2, hiff]
    · exact fun z hz hz1 => absurd hz1 (hWs z hz.1.2)
    · exact (hUs z hz.1.1.1 hz.2).2 (hdiff hd)
  -- a zero
  obtain ⟨r, n, hn₁, hn₂, hline, K, hK, hKre, hKpre⟩ :=
    h.exists_zeroBox hN hac hs (hG _ hs.2) hps h1
  obtain ⟨-, -, -, -, -, K', hK', hKre', hKpre'⟩ :=
    h.exists_zeroBox hN hac ht (hG _ ht.2) hpt ((heq p hps hpt).trans h1)
  have full : ∀ {x : L.squares} {up}, (∀ᶠ z in 𝓝[(x : Square).carrier] p, z ∈ Q x up) →
      ∃ U ∈ 𝓝 p, U ∩ (x : Square).carrier ⊆ Q x up := fun hx => by
    obtain ⟨U, hU, hUx⟩ := (eventually_nhdsWithin_iff.1 hx).exists_mem
    exact ⟨U, hU, fun z hz => hUx z hz.1 hz.2⟩
  by_cases hf : L.sideFactor s us = L.sideFactor t ut
  swap
  · have hne : s ≠ t := fun e => by
      subst e
      exact hf (by rw [Layout.up_eq_of_inSector hac hs.1 hsec])
    obtain ⟨u, w, hu, hw, hiff⟩ :=
      Layout.exists_edgeValue_of_faces hac hsec hne hps hpt hn₁ hn₂
    obtain ⟨U, hU, hUQ⟩ := full (hQ.suture s t us ut u w hs ht hne hu
      (Layout.edgeValue_eq_of_ne_neg hu hw fun e => hf (hiff.2 e)) p ⟨hps, hpt⟩)
    exact ⟨U, hU, fun h' => absurd h' hf, fun _ => hUQ⟩
  set a := L.sideFactor s us with ha
  have ha₁ : a = 1 ∨ a = -1 := by
    rw [ha, Layout.sideFactor]
    split_ifs <;> simp
  -- on each side the property is constant
  have hconst : ∀ (x : L.squares) up, L.IsFaceOf c₀ x up → ∀ K : Set (ℝ × ℝ × ℝ),
      (∀ σ : ℝ, σ = 1 ∨ σ = -1 → IsPreconnected
        {z ∈ K ∩ (x : Square).carrier | 0 < σ * (G ((x : Square).cubeOn up) z).im}) →
      ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ z ∈ K ∩ (x : Square).carrier,
        0 < σ * (G ((x : Square).cubeOn up) z).im → ∀ z' ∈ K ∩ (x : Square).carrier,
        0 < σ * (G ((x : Square).cubeOn up) z').im → (z ∈ Q x up ↔ z' ∈ Q x up) :=
    fun x up hx K hpre σ hσ z hz hzσ z' hz' hzσ' =>
      IsPreconnected.mem_iff_of_eventually (hpre σ hσ)
        (fun q hq => nhdsWithin_mono _ (fun _ hw => hw.1.2)
        (hQ.off x up hx q hq.1.2 fun e => by simp [e] at hq)) ⟨hz, hzσ⟩ ⟨hz', hzσ'⟩
  -- the two faces agree on each side
  have hagree : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ z ∈ K ∩ K' ∩ (s : Square).carrier,
      0 < σ * (G ((s : Square).cubeOn us) z).im → ∀ z' ∈ K ∩ K' ∩ (t : Square).carrier,
      0 < σ * (G ((t : Square).cubeOn ut) z').im → (z ∈ Q s us ↔ z' ∈ Q t ut) := by
    intro σ hσ z hz hzσ z' hz' hzσ'
    obtain ⟨q, hqU, hqσ, hqall⟩ := hline σ hσ (K ∩ K') (inter_mem hK hK')
    have hqs := hqall s hps
    have hqt := hqall t hpt
    have hq1 : G ((s : Square).cubeOn us) q ≠ 1 := fun e => by simp [e] at hqσ
    rw [hconst s us hs K hKpre σ hσ z ⟨hz.1.1, hz.2⟩ hzσ q ⟨hqU.1, hqs⟩ hqσ,
      hconst t ut ht K' hKpre' σ hσ z' ⟨hz'.1.2, hz'.2⟩ hzσ' q ⟨hqU.2, hqt⟩
        (by rwa [heq q hqs hqt])]
    exact (mem_iff_of_ne_one hN hac h hG hQ hs ht hsec hqs hqt hq1).1
  by_cases hm : ∃ z ∈ K ∩ K' ∩ (s : Square).carrier,
      a * (G ((s : Square).cubeOn us) z).im < 0 ∧ z ∈ Q s us
  · -- all points are good next to the zero
    obtain ⟨z₀, hz₀, hz₀a, hz₀Q⟩ := hm
    have hna : (-a = 1 ∨ -a = -1) := by rcases ha₁ with e | e <;> simp [e]
    have hfs : ∀ᶠ z in 𝓝[(s : Square).carrier] p, z ∈ Q s us := by
      refine hQ.rim s us hs p hps h1 (frequently_nhdsWithin_iff.2
        (frequently_iff.2 fun {W} hW => ?_))
      obtain ⟨q, hqW, hqσ, hqall⟩ := hline (-a) hna (W ∩ K) (inter_mem hW hK)
      exact ⟨q, hqW.1, ⟨by linarith, (hconst s us hs K hKpre (-a) hna z₀ ⟨hz₀.1.1, hz₀.2⟩
        (by linarith) q ⟨hqW.2, hqall s hps⟩ hqσ).1 hz₀Q⟩, hqall s hps⟩
    have hft : ∀ᶠ z in 𝓝[(t : Square).carrier] p, z ∈ Q t ut := by
      refine hQ.rim t ut ht p hpt ((heq p hps hpt).trans h1) (frequently_nhdsWithin_iff.2
        (frequently_iff.2 fun {W} hW => ?_))
      obtain ⟨q, hqW, hqσ, hqall⟩ := hline (-a) hna (W ∩ (K ∩ K'))
        (inter_mem hW (inter_mem hK hK'))
      have hqt' := heq q (hqall s hps) (hqall t hpt)
      exact ⟨q, hqW.1, ⟨by rw [hqt', ← hf]; linarith, (hagree (-a) hna z₀ hz₀ (by linarith) q
        ⟨hqW.2, hqall t hpt⟩ (by rw [hqt']; linarith)).1 hz₀Q⟩, hqall t hpt⟩
    obtain ⟨U, hU, hUQ⟩ := full hfs
    obtain ⟨V, hV, hVQ⟩ := full hft
    refine ⟨U ∩ V, inter_mem hU hV, fun _ => ⟨fun z hz z' hz' _ _ _ => ?_, ?_⟩,
      fun h' => absurd hf h'⟩
    · exact iff_of_true (hUQ ⟨hz.1.1, hz.2⟩) (hVQ ⟨hz'.1.2, hz'.2⟩)
    · exact fun _ _ _ _ _ _ _ x hx => hVQ ⟨hx.1.2, hx.2⟩
  refine ⟨K ∩ K', inter_mem hK hK', fun _ => ⟨?_, ?_⟩, fun h' => absurd hf h'⟩
  · intro z hz z' hz' hz1 hz'1 hside
    have hpos := hside (hKre z ⟨hz.1.1, hz.2⟩) (hKre' z' ⟨hz'.1.2, hz'.2⟩)
    rcases lt_or_gt_of_ne (show (G ((s : Square).cubeOn us) z).im ≠ 0 from fun e => by
      simp [e] at hpos) with hneg | hp'
    · exact hagree (-1) (.inr rfl) z hz (by linarith) z' hz'
        (by linarith [neg_of_mul_pos_right hpos hneg.le])
    · exact hagree 1 (.inl rfl) z hz (by linarith) z' hz'
        (by linarith [pos_of_mul_pos_right hpos hp'.le])
  · exact fun z _ _ z' hz' hm' hQ' => absurd ⟨z', hz', hm', hQ'⟩ hm

end FloerLinks.Lattice

end
