/-
Equations of the tree of Piccirillo's knot, part 19.
-/
import Canon.Lemmas.Knot.PiccirilloCycle.Layer107
import Canon.Lemmas.Knot.PiccirilloCycle.Layer62
import Canon.Lemmas.Knot.PiccirilloCycle.Layers

/-!
# Equations of the tree of Piccirillo's knot, part 19

The checks of Lee's equation for generators of the nodes
3, 6, 7, 10, 13, 14, 19, 24, 25, 29, 30, 31, 35, 38, 39, 43,
44, 48, 49, 51, 52, 58, 59, 60, 65, 69, 70, 71, 75, 76, 80, 81,
82, 85, 88, 89, 92, 95, 98, 101, 102, 103, 108.
-/

namespace Knot

namespace PiccirilloCycle

open KhovanovB ColourCycle

/-- Lee's equation at the generators `0` to `3` of node 3. -/
theorem equations3_from0 :
    (List.range' 0 4).all (equationOK layer3 layer1 layer2 2 2) = true := by
  decide +kernel

/-- Lee's equation at the generators `0` to `3` of node 6. -/
theorem equations6_from0 :
    (List.range' 0 4).all (equationOK layer6 layer4 layer5 2 2) = true := by
  decide +kernel

/-- Lee's equation at the generators `0` to `9` of node 7. -/
theorem equations7_from0 :
    (List.range' 0 10).all (equationOK layer7 layer3 layer6 4 4) = true := by
  decide +kernel

/-- Lee's equation at the generators `0` to `3` of node 10. -/
theorem equations10_from0 :
    (List.range' 0 4).all (equationOK layer10 layer8 layer9 2 2) = true := by
  decide +kernel

/-- Lee's equation at the generators `0` to `2` of node 13. -/
theorem equations13_from0 :
    (List.range' 0 3).all (equationOK layer13 layer11 layer12 2 2) = true := by
  decide +kernel

/-- Lee's equation at the generators `0` to `9` of node 14. -/
theorem equations14_from0 :
    (List.range' 0 10).all (equationOK layer14 layer10 layer13 4 3) = true := by
  decide +kernel

/-- Lee's equation at the generators `0` to `3` of node 19. -/
theorem equations19_from0 :
    (List.range' 0 4).all (equationOK layer19 layer17 layer18 2 2) = true := by
  decide +kernel

/-- Lee's equation at the generators `0` to `3` of node 24. -/
theorem equations24_from0 :
    (List.range' 0 4).all (equationOK layer24 layer22 layer23 2 2) = true := by
  decide +kernel

/-- Lee's equation at the generators `0` to `7` of node 25. -/
theorem equations25_from0 :
    (List.range' 0 8).all (equationOK layer25 layer21 layer24 3 4) = true := by
  decide +kernel

/-- Lee's equation at the generators `0` to `3` of node 29. -/
theorem equations29_from0 :
    (List.range' 0 4).all (equationOK layer29 layer27 layer28 2 2) = true := by
  decide +kernel

/-- Lee's equation at the generators `0` to `6` of node 30. -/
theorem equations30_from0 :
    (List.range' 0 7).all (equationOK layer30 layer26 layer29 3 4) = true := by
  decide +kernel

/-- Lee's equation at the generators `0` to `32` of node 31. -/
theorem equations31_from0 :
    (List.range' 0 33).all (equationOK layer31 layer25 layer30 6 8) = true := by
  decide +kernel

/-- Lee's equation at the generators `0` to `2` of node 35. -/
theorem equations35_from0 :
    (List.range' 0 3).all (equationOK layer35 layer33 layer34 2 2) = true := by
  decide +kernel

/-- Lee's equation at the generators `0` to `3` of node 38. -/
theorem equations38_from0 :
    (List.range' 0 4).all (equationOK layer38 layer36 layer37 2 2) = true := by
  decide +kernel

/-- Lee's equation at the generators `0` to `5` of node 39. -/
theorem equations39_from0 :
    (List.range' 0 6).all (equationOK layer39 layer35 layer38 4 4) = true := by
  decide +kernel

/-- Lee's equation at the generators `0` to `3` of node 43. -/
theorem equations43_from0 :
    (List.range' 0 4).all (equationOK layer43 layer41 layer42 2 2) = true := by
  decide +kernel

/-- Lee's equation at the generators `0` to `7` of node 44. -/
theorem equations44_from0 :
    (List.range' 0 8).all (equationOK layer44 layer40 layer43 3 4) = true := by
  decide +kernel

/-- Lee's equation at the generators `0` to `3` of node 48. -/
theorem equations48_from0 :
    (List.range' 0 4).all (equationOK layer48 layer46 layer47 2 2) = true := by
  decide +kernel

/-- Lee's equation at the generators `0` to `4` of node 49. -/
theorem equations49_from0 :
    (List.range' 0 5).all (equationOK layer49 layer45 layer48 3 4) = true := by
  decide +kernel

/-- Lee's equation at the generators `0` to `8` of node 51. -/
theorem equations51_from0 :
    (List.range' 0 9).all (equationOK layer51 layer49 layer50 4 2) = true := by
  decide +kernel

/-- Lee's equation at the generators `0` to `16` of node 52. -/
theorem equations52_from0 :
    (List.range' 0 17).all (equationOK layer52 layer44 layer51 7 10) = true := by
  decide +kernel

/-- Lee's equation at the generators `0` to `3` of node 58. -/
theorem equations58_from0 :
    (List.range' 0 4).all (equationOK layer58 layer56 layer57 2 2) = true := by
  decide +kernel

/-- Lee's equation at the generators `0` to `4` of node 59. -/
theorem equations59_from0 :
    (List.range' 0 5).all (equationOK layer59 layer55 layer58 3 4) = true := by
  decide +kernel

/-- Lee's equation at the generators `0` to `9` of node 60. -/
theorem equations60_from0 :
    (List.range' 0 10).all (equationOK layer60 layer54 layer59 4 5) = true := by
  decide +kernel

/-- Lee's equation at the generators `0` to `3` of node 65. -/
theorem equations65_from0 :
    (List.range' 0 4).all (equationOK layer65 layer63 layer64 2 2) = true := by
  decide +kernel

/-- Lee's equation at the generators `0` to `2` of node 69. -/
theorem equations69_from0 :
    (List.range' 0 3).all (equationOK layer69 layer67 layer68 2 2) = true := by
  decide +kernel

/-- Lee's equation at the generators `0` to `5` of node 70. -/
theorem equations70_from0 :
    (List.range' 0 6).all (equationOK layer70 layer66 layer69 3 3) = true := by
  decide +kernel

/-- Lee's equation at the generators `0` to `22` of node 71. -/
theorem equations71_from0 :
    (List.range' 0 23).all (equationOK layer71 layer65 layer70 5 6) = true := by
  decide +kernel

/-- Lee's equation at the generators `0` to `2` of node 75. -/
theorem equations75_from0 :
    (List.range' 0 3).all (equationOK layer75 layer73 layer74 2 2) = true := by
  decide +kernel

/-- Lee's equation at the generators `0` to `5` of node 76. -/
theorem equations76_from0 :
    (List.range' 0 6).all (equationOK layer76 layer72 layer75 3 3) = true := by
  decide +kernel

/-- Lee's equation at the generators `0` to `2` of node 80. -/
theorem equations80_from0 :
    (List.range' 0 3).all (equationOK layer80 layer78 layer79 2 2) = true := by
  decide +kernel

/-- Lee's equation at the generators `0` to `5` of node 81. -/
theorem equations81_from0 :
    (List.range' 0 6).all (equationOK layer81 layer77 layer80 3 3) = true := by
  decide +kernel

/-- Lee's equation at the generators `0` to `12` of node 82. -/
theorem equations82_from0 :
    (List.range' 0 13).all (equationOK layer82 layer76 layer81 6 6) = true := by
  decide +kernel

/-- Lee's equation at the generators `0` to `3` of node 85. -/
theorem equations85_from0 :
    (List.range' 0 4).all (equationOK layer85 layer83 layer84 2 2) = true := by
  decide +kernel

/-- Lee's equation at the generators `0` to `3` of node 88. -/
theorem equations88_from0 :
    (List.range' 0 4).all (equationOK layer88 layer86 layer87 2 2) = true := by
  decide +kernel

/-- Lee's equation at the generators `0` to `12` of node 89. -/
theorem equations89_from0 :
    (List.range' 0 13).all (equationOK layer89 layer85 layer88 4 4) = true := by
  decide +kernel

/-- Lee's equation at the generators `0` to `3` of node 92. -/
theorem equations92_from0 :
    (List.range' 0 4).all (equationOK layer92 layer90 layer91 2 2) = true := by
  decide +kernel

/-- Lee's equation at the generators `0` to `3` of node 95. -/
theorem equations95_from0 :
    (List.range' 0 4).all (equationOK layer95 layer93 layer94 2 2) = true := by
  decide +kernel

/-- Lee's equation at the generators `0` to `3` of node 98. -/
theorem equations98_from0 :
    (List.range' 0 4).all (equationOK layer98 layer96 layer97 2 2) = true := by
  decide +kernel

/-- Lee's equation at the generators `0` to `3` of node 101. -/
theorem equations101_from0 :
    (List.range' 0 4).all (equationOK layer101 layer99 layer100 2 2) = true := by
  decide +kernel

/-- Lee's equation at the generators `0` to `8` of node 102. -/
theorem equations102_from0 :
    (List.range' 0 9).all (equationOK layer102 layer98 layer101 4 4) = true := by
  decide +kernel

/-- Lee's equation at the generators `0` to `23` of node 103. -/
theorem equations103_from0 :
    (List.range' 0 24).all (equationOK layer103 layer95 layer102 6 9) = true := by
  decide +kernel

/-- Lee's equation at the generators `0` to `0` of node 108. -/
theorem equations108_from0 :
    (List.range' 0 1).all (equationOK layer108 layer62 layer107 15 252) = true := by
  decide +kernel

end PiccirilloCycle

end Knot
