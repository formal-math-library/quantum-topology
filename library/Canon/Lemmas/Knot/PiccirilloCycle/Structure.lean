/-
Structure of the smaller nodes of the tree of Piccirillo's knot.
-/
import Canon.Lemmas.Knot.PiccirilloCycle.Layer107
import Canon.Lemmas.Knot.PiccirilloCycle.Layer62
import Canon.Lemmas.Knot.PiccirilloCycle.Layers

/-!
# Structure of the smaller nodes of the tree of Piccirillo's knot

A node passes the check of tables, heights and degrees.
-/

namespace Knot

namespace PiccirilloCycle

open KhovanovB ColourCycle

/-- The tables, heights and degrees of node 3. -/
theorem structure3 :
    structureOK 110 layer3 layer1 layer2
      [42]
      [41] = true := by
  decide +kernel

/-- The tables, heights and degrees of node 6. -/
theorem structure6 :
    structureOK 110 layer6 layer4 layer5
      [7]
      [6] = true := by
  decide +kernel

/-- The tables, heights and degrees of node 7. -/
theorem structure7 :
    structureOK 110 layer7 layer3 layer6
      [42, 41]
      [7, 6] = true := by
  decide +kernel

/-- The tables, heights and degrees of node 10. -/
theorem structure10 :
    structureOK 110 layer10 layer8 layer9
      [9]
      [40] = true := by
  decide +kernel

/-- The tables, heights and degrees of node 13. -/
theorem structure13 :
    structureOK 110 layer13 layer11 layer12
      [31]
      [8] = true := by
  decide +kernel

/-- The tables, heights and degrees of node 14. -/
theorem structure14 :
    structureOK 110 layer14 layer10 layer13
      [9, 40]
      [31, 8] = true := by
  decide +kernel

/-- The tables, heights and degrees of node 15. -/
theorem structure15 :
    structureOK 110 layer15 layer7 layer14
      [42, 41, 7, 6]
      [9, 40, 31, 8] = true := by
  decide +kernel

/-- The tables, heights and degrees of node 16. -/
theorem structure16 :
    structureOK 110 layer16 layer0 layer15
      [52]
      [42, 41, 7, 6, 9, 40, 31, 8] = true := by
  decide +kernel

/-- The tables, heights and degrees of node 19. -/
theorem structure19 :
    structureOK 110 layer19 layer17 layer18
      [32]
      [33] = true := by
  decide +kernel

/-- The tables, heights and degrees of node 20. -/
theorem structure20 :
    structureOK 110 layer20 layer16 layer19
      [52, 42, 41, 7, 6, 9, 40, 31, 8]
      [32, 33] = true := by
  decide +kernel

/-- The tables, heights and degrees of node 24. -/
theorem structure24 :
    structureOK 110 layer24 layer22 layer23
      [19]
      [20] = true := by
  decide +kernel

/-- The tables, heights and degrees of node 25. -/
theorem structure25 :
    structureOK 110 layer25 layer21 layer24
      [18]
      [19, 20] = true := by
  decide +kernel

/-- The tables, heights and degrees of node 29. -/
theorem structure29 :
    structureOK 110 layer29 layer27 layer28
      [5]
      [34] = true := by
  decide +kernel

/-- The tables, heights and degrees of node 30. -/
theorem structure30 :
    structureOK 110 layer30 layer26 layer29
      [21]
      [5, 34] = true := by
  decide +kernel

/-- The tables, heights and degrees of node 31. -/
theorem structure31 :
    structureOK 110 layer31 layer25 layer30
      [18, 19, 20]
      [21, 5, 34] = true := by
  decide +kernel

/-- The tables, heights and degrees of node 32. -/
theorem structure32 :
    structureOK 110 layer32 layer20 layer31
      [52, 42, 41, 7, 6, 9, 40, 31, 8, 32, 33]
      [18, 19, 20, 21, 5, 34] = true := by
  decide +kernel

/-- The tables, heights and degrees of node 35. -/
theorem structure35 :
    structureOK 110 layer35 layer33 layer34
      [39]
      [22] = true := by
  decide +kernel

/-- The tables, heights and degrees of node 38. -/
theorem structure38 :
    structureOK 110 layer38 layer36 layer37
      [10]
      [11] = true := by
  decide +kernel

/-- The tables, heights and degrees of node 39. -/
theorem structure39 :
    structureOK 110 layer39 layer35 layer38
      [39, 22]
      [10, 11] = true := by
  decide +kernel

/-- The tables, heights and degrees of node 43. -/
theorem structure43 :
    structureOK 110 layer43 layer41 layer42
      [50]
      [49] = true := by
  decide +kernel

/-- The tables, heights and degrees of node 44. -/
theorem structure44 :
    structureOK 110 layer44 layer40 layer43
      [51]
      [50, 49] = true := by
  decide +kernel

/-- The tables, heights and degrees of node 48. -/
theorem structure48 :
    structureOK 110 layer48 layer46 layer47
      [37]
      [23] = true := by
  decide +kernel

/-- The tables, heights and degrees of node 49. -/
theorem structure49 :
    structureOK 110 layer49 layer45 layer48
      [38]
      [37, 23] = true := by
  decide +kernel

/-- The tables, heights and degrees of node 51. -/
theorem structure51 :
    structureOK 110 layer51 layer49 layer50
      [38, 37, 23]
      [36] = true := by
  decide +kernel

/-- The tables, heights and degrees of node 52. -/
theorem structure52 :
    structureOK 110 layer52 layer44 layer51
      [51, 50, 49]
      [38, 37, 23, 36] = true := by
  decide +kernel

/-- The tables, heights and degrees of node 53. -/
theorem structure53 :
    structureOK 110 layer53 layer39 layer52
      [39, 22, 10, 11]
      [51, 50, 49, 38, 37, 23, 36] = true := by
  decide +kernel

/-- The tables, heights and degrees of node 58. -/
theorem structure58 :
    structureOK 110 layer58 layer56 layer57
      [29]
      [12] = true := by
  decide +kernel

/-- The tables, heights and degrees of node 59. -/
theorem structure59 :
    structureOK 110 layer59 layer55 layer58
      [30]
      [29, 12] = true := by
  decide +kernel

/-- The tables, heights and degrees of node 60. -/
theorem structure60 :
    structureOK 110 layer60 layer54 layer59
      [24]
      [30, 29, 12] = true := by
  decide +kernel

/-- The tables, heights and degrees of node 61. -/
theorem structure61 :
    structureOK 110 layer61 layer53 layer60
      [39, 22, 10, 11, 51, 50, 49, 38, 37, 23, 36]
      [24, 30, 29, 12] = true := by
  decide +kernel

/-- The tables, heights and degrees of node 65. -/
theorem structure65 :
    structureOK 110 layer65 layer63 layer64
      [53]
      [43] = true := by
  decide +kernel

/-- The tables, heights and degrees of node 69. -/
theorem structure69 :
    structureOK 110 layer69 layer67 layer68
      [1]
      [35] = true := by
  decide +kernel

/-- The tables, heights and degrees of node 70. -/
theorem structure70 :
    structureOK 110 layer70 layer66 layer69
      [17]
      [1, 35] = true := by
  decide +kernel

/-- The tables, heights and degrees of node 71. -/
theorem structure71 :
    structureOK 110 layer71 layer65 layer70
      [53, 43]
      [17, 1, 35] = true := by
  decide +kernel

/-- The tables, heights and degrees of node 75. -/
theorem structure75 :
    structureOK 110 layer75 layer73 layer74
      [2]
      [48] = true := by
  decide +kernel

/-- The tables, heights and degrees of node 76. -/
theorem structure76 :
    structureOK 110 layer76 layer72 layer75
      [4]
      [2, 48] = true := by
  decide +kernel

/-- The tables, heights and degrees of node 80. -/
theorem structure80 :
    structureOK 110 layer80 layer78 layer79
      [3]
      [13] = true := by
  decide +kernel

/-- The tables, heights and degrees of node 81. -/
theorem structure81 :
    structureOK 110 layer81 layer77 layer80
      [47]
      [3, 13] = true := by
  decide +kernel

/-- The tables, heights and degrees of node 82. -/
theorem structure82 :
    structureOK 110 layer82 layer76 layer81
      [4, 2, 48]
      [47, 3, 13] = true := by
  decide +kernel

/-- The tables, heights and degrees of node 85. -/
theorem structure85 :
    structureOK 110 layer85 layer83 layer84
      [46]
      [14] = true := by
  decide +kernel

/-- The tables, heights and degrees of node 88. -/
theorem structure88 :
    structureOK 110 layer88 layer86 layer87
      [45]
      [15] = true := by
  decide +kernel

/-- The tables, heights and degrees of node 89. -/
theorem structure89 :
    structureOK 110 layer89 layer85 layer88
      [46, 14]
      [45, 15] = true := by
  decide +kernel

/-- The tables, heights and degrees of node 92. -/
theorem structure92 :
    structureOK 110 layer92 layer90 layer91
      [28]
      [25] = true := by
  decide +kernel

/-- The tables, heights and degrees of node 95. -/
theorem structure95 :
    structureOK 110 layer95 layer93 layer94
      [54]
      [0] = true := by
  decide +kernel

/-- The tables, heights and degrees of node 98. -/
theorem structure98 :
    structureOK 110 layer98 layer96 layer97
      [16]
      [44] = true := by
  decide +kernel

/-- The tables, heights and degrees of node 101. -/
theorem structure101 :
    structureOK 110 layer101 layer99 layer100
      [26]
      [27] = true := by
  decide +kernel

/-- The tables, heights and degrees of node 102. -/
theorem structure102 :
    structureOK 110 layer102 layer98 layer101
      [16, 44]
      [26, 27] = true := by
  decide +kernel

/-- The tables, heights and degrees of node 103. -/
theorem structure103 :
    structureOK 110 layer103 layer95 layer102
      [54, 0]
      [16, 44, 26, 27] = true := by
  decide +kernel

/-- The tables, heights and degrees of node 104. -/
theorem structure104 :
    structureOK 110 layer104 layer92 layer103
      [28, 25]
      [54, 0, 16, 44, 26, 27] = true := by
  decide +kernel

/-- The tables, heights and degrees of node 105. -/
theorem structure105 :
    structureOK 110 layer105 layer89 layer104
      [46, 14, 45, 15]
      [28, 25, 54, 0, 16, 44, 26, 27] = true := by
  decide +kernel

/-- The tables, heights and degrees of node 108. -/
theorem structure108 :
    structureOK 110 layer108 layer62 layer107
      [52, 42, 41, 7, 6, 9, 40, 31, 8, 32, 33, 18, 19, 20,
      21, 5, 34, 39, 22, 10, 11, 51, 50, 49, 38, 37, 23, 36,
      24, 30, 29, 12]
      [53, 43, 17, 1, 35, 4, 2, 48, 47, 3, 13, 46, 14, 45,
      15, 28, 25, 54, 0, 16, 44, 26, 27] = true := by
  decide +kernel

end PiccirilloCycle

end Knot
