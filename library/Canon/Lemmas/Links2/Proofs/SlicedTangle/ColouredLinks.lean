import Canon.Bridge.Proofs.Diagram.ClosureNumbering
import Canon.Lemmas.Links.Proofs.Tangle.CrossBundles
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.LinkSum

/-!
# Coloured diagrams of framed links

A diagram that is numbered by the components of a framed link can be coloured component by
component.  The coloured diagrams of two framed links are isotopic exactly when an isotopy of the
framed links carries every component to one of the same colour, and every coloured diagram without
ends and coupons is that of a framed link.

## Main results

* `Canon.SlicedTangle.IsNumberedDiagram.equivalent_colourStrands_iff`
* `Canon.SlicedTangle.exists_isNumberedDiagram_colourStrands_eq`
-/

noncomputable section

namespace Canon.SlicedTangle

open Published.Links.CrossBundles (exists_lift_equivalent)

variable {κ κ' : Type}

/-- Two colourings of a word in which every label occurs agree if they give the same word. -/
theorem eq_of_recolour_eq {w : List (Slice κ (NoCoupon κ))}
    (hw : ∀ i, ∃ x ∈ w, ∃ a ∈ x.src ++ x.tgt, a.1 = i) {f g : κ → κ'}
    (h : recolour f w = recolour g w) : f = g := by
  funext i
  obtain ⟨x, hx, a, ha, rfl⟩ := hw i
  have e : (x.colourStrands f : Slice κ' (NoCoupon κ')) = x.colourStrands g :=
    List.map_inj_left.1 h x hx
  have e' : (x.src ++ x.tgt).map (Prod.map f _root_.id) =
      (x.src ++ x.tgt).map (Prod.map g _root_.id) := by
    simp only [List.map_append, ← Slice.src_colourStrands (Coupon := NoCoupon κ'),
      ← Slice.tgt_colourStrands (Coupon := NoCoupon κ'), e]
  exact congrArg Prod.fst (List.map_inj_left.1 e' a ha)

/-- If the labels of a closed word are those of its components, then every colouring of the same
diagram gives each label one colour. -/
theorem exists_recolour_eq {w : List (Slice κ (NoCoupon κ))} {w' : List (Slice κ' (NoCoupon κ'))}
    (hc : ColourConnected w) (hw : ∀ i, ∃ x ∈ w, ∃ a ∈ x.src ++ x.tgt, a.1 = i)
    (hp : IsPath [] w []) (hp' : IsPath [] w' [])
    (h : recolour (fun _ => ()) w = recolour (fun _ => ()) w') :
    ∃ f : κ → κ', recolour f w = w' := by
  obtain ⟨v, rfl, rfl⟩ := exists_pairedWord h
  have hv : IsPath [] v [] := isPath_of_pairs (s := []) (t := []) hp hp'
  have tgt : ∀ x ∈ v, ∀ a ∈ x.src ++ x.tgt, ∃ y ∈ v, a ∈ y.tgt := fun x hx a ha =>
    (exists_mem_tgt hv x hx a ha).resolve_left List.not_mem_nil
  have occ : ∀ i, ∃ x ∈ v, ∃ a ∈ x.src ++ x.tgt, a.1.1 = i := fun i => by
    obtain ⟨x, hx, a, ha, rfl⟩ := hw i
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
    rw [Slice.src_colourStrands, Slice.tgt_colourStrands, ← List.map_append] at ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    exact ⟨z, hz, b, hb, rfl⟩
  choose x hx a ha hfst using occ
  refine ⟨fun i => (a i).1.2, ?_⟩
  rw [recolour, recolour, List.map_map]
  refine List.map_congr_left fun z hz =>
    (Slice.colourStrands_colourStrands _ _ z).trans (Slice.colourStrands_congr fun b hb => ?_)
  obtain ⟨y, hy, h⟩ := tgt z hz b hb
  obtain ⟨y', hy', h'⟩ := tgt _ (hx b.1.1) _ (ha b.1.1)
  exact congrArg Prod.snd (hc Prod.fst v hv rfl y' hy' _ h' y hy b h (hfst b.1.1))

/-- **Every coloured diagram is that of a framed link** whose components have colours. -/
theorem exists_isNumberedDiagram_colourStrands_eq (D : SlicedTangle κ (NoCoupon κ) [] []) :
    ∃ (F : SpatialFramedLink)
      (d : SlicedTangle (Fin F.numComponents) (NoCoupon (Fin F.numComponents)) [] [])
      (c : Fin F.numComponents → κ), d.IsNumberedDiagram ∧ d.colourStrands c = D := by
  let D₀ : SlicedTangle Unit (NoCoupon Unit) [] [] := D.colourStrands fun _ => ()
  obtain ⟨-, L, -, hL⟩ := LinkDiagram.IsPlanar.exists_represents (isPlanar_linkDiagram D₀)
  obtain ⟨d, hd, e⟩ := exists_isNumberedDiagram (F := L.blackboard hL.1.immersed)
    ⟨L, hL, SpatialFramedLink.isIsotopic_refl _⟩
  obtain ⟨c, hc⟩ := exists_recolour_eq hd.colourConnected hd.isComponentLabelled.2 d.isPath D.isPath
    (congrArg SlicedTangle.slices e)
  exact ⟨_, d, c, hd, SlicedTangle.ext hc⟩

variable {F G : SpatialFramedLink}
  {d : SlicedTangle (Fin F.numComponents) (NoCoupon (Fin F.numComponents)) [] []}
  {d' : SlicedTangle (Fin G.numComponents) (NoCoupon (Fin G.numComponents)) [] []}

namespace IsNumberedDiagram

/-- If the coloured diagrams of two framed links are isotopic, then the components of the second
link are components of the first one of the same colours, and with these numbers the diagram of the
second link is isotopic to that of the first. -/
theorem exists_equivalent_of_colourStrands (hd : d.IsNumberedDiagram) (hd' : d'.IsNumberedDiagram)
    {c : Fin F.numComponents → κ} {c' : Fin G.numComponents → κ}
    (h : Equivalent (d.colourStrands c : SlicedTangle κ (NoCoupon κ) [] [])
      (d'.colourStrands c')) :
    ∃ σ : Fin G.numComponents → Fin F.numComponents, σ.Injective ∧ c ∘ σ = c' ∧
      Equivalent (d'.colourStrands σ :
        SlicedTangle _ (NoCoupon (Fin F.numComponents)) [] []) d := by
  obtain ⟨e, he, i⟩ := (exists_lift_equivalent (s := []) (t := []) h).1 d rfl
  have he : recolour c e.slices = recolour c' d'.slices := congrArg SlicedTangle.slices he
  have comp : ∀ {α β γ : Type} (f : α → β) (g : β → γ) (w : List (Slice α (NoCoupon α))),
      recolour g (recolour f w) = recolour (g ∘ f) w := fun f g w => by
    simp [recolour, Function.comp_def, Slice.colourStrands_colourStrands]
  obtain ⟨-, hocc⟩ := hd'.isComponentLabelled
  obtain ⟨σ, hσ⟩ := exists_recolour_eq hd'.colourConnected hocc d'.isPath e.isPath
    (by simpa [comp, Function.comp_def] using congrArg (recolour fun _ => ()) he.symm)
  have hc : ColourConnected e.slices :=
    hd.colourConnected.of_plainIsotopic (WordIsotopic.plain ⟨d.isPath, e.isPath, i⟩)
  have tgt : ∀ i, ∃ y ∈ d'.slices, ∃ a ∈ y.tgt, a.1 = i := fun i => by
    obtain ⟨x, hx, a, ha, rfl⟩ := hocc i
    obtain ⟨y, hy, h⟩ := (exists_mem_tgt d'.isPath x hx a ha).resolve_left List.not_mem_nil
    exact ⟨y, hy, a, h, rfl⟩
  refine ⟨σ, fun i j hij => ?_, eq_of_recolour_eq hocc ?_, ?_⟩
  · obtain ⟨x, hx, a, ha, rfl⟩ := tgt i
    obtain ⟨y, hy, b, hb, rfl⟩ := tgt j
    exact hc σ _ d'.isPath hσ x hx a ha y hy b hb hij
  · rw [← comp, hσ, he]
  · have : (d'.colourStrands σ : SlicedTangle _ (NoCoupon (Fin F.numComponents)) [] []) = e :=
      SlicedTangle.ext hσ
    exact this ▸ i.symm

/-- **Coloured diagrams of framed links.**  Give the components of two framed links colours.  Their
coloured diagrams are isotopic exactly when an isotopy of the framed links carries each component to
one of the same colour. -/
theorem equivalent_colourStrands_iff (hd : d.IsNumberedDiagram) (hd' : d'.IsNumberedDiagram)
    (c : Fin F.numComponents → κ) (c' : Fin G.numComponents → κ) :
    Equivalent (d.colourStrands c : SlicedTangle κ (NoCoupon κ) [] []) (d'.colourStrands c') ↔
      ∃ σ : Fin F.numComponents ≃ Fin G.numComponents, F.IsIsotopicVia G σ ∧
        ∀ i, c' (σ i) = c i := by
  constructor
  · intro h
    obtain ⟨σ, hσ, -, -⟩ := exists_equivalent_of_colourStrands hd hd' h
    obtain ⟨τ, hτ, hc, i⟩ := exists_equivalent_of_colourStrands hd' hd h.symm
    have hb : τ.Bijective := (Fintype.bijective_iff_injective_and_card τ).2
      ⟨hτ, le_antisymm (Fintype.card_le_of_injective τ hτ) (Fintype.card_le_of_injective σ hσ)⟩
    let ρ := Equiv.ofBijective τ hb
    have hw : WordIsotopic [] [] (d.slices.map (Slice.colourStrands ρ)) d'.slices :=
      ⟨(d.colourStrands ρ).isPath, d'.isPath, i⟩
    obtain ⟨e, ψ, r, H, he⟩ := hd.isIsotopicMatching_of_plainIsotopic hd' ρ hw.plain
    obtain rfl : e = ρ := Equiv.ext he
    refine ⟨ρ, SpatialFramedLink.isIsotopicVia_of_framingNumber_eq ρ ψ r H fun k => ?_,
      fun k => congrFun hc k⟩
    rw [← hd'.selfWrithe_eq, ← hd.selfWrithe_eq, ← hw.selfWrithe_eq,
      selfWrithe_colourStrands ρ.injective]
  · rintro ⟨σ, hσ, hc⟩
    have := ((hd.colourStrands_of_isIsotopicVia hσ).equivalent hd').colourStrands
      (Coupon' := NoCoupon κ) c'
    have e : ((d.colourStrands σ : SlicedTangle _ (NoCoupon (Fin G.numComponents)) [] []
        ).colourStrands c' : SlicedTangle κ (NoCoupon κ) [] []) = d.colourStrands c := by
      refine SlicedTangle.ext ?_
      simp [colourStrands, Slice.colourStrands_colourStrands, Function.comp_def, hc]
    exact e ▸ this

end IsNumberedDiagram

end Canon.SlicedTangle
